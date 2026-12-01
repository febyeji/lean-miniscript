"""Transaction fixtures for differential VerifyScript checks. All keys are test keys."""

import hashlib
import random
from dataclasses import dataclass, replace
from functools import lru_cache

from test_framework import key, messages, script

P2SH, CLEAN, WITNESS, TAPROOT = 1, 1 << 8, 1 << 11, 1 << 17
ALL = (1 << 21) - 1
AMOUNT = 123456
SECRET = (1).to_bytes(32, "big")
XONLY = key.compute_xonly_pubkey(SECRET)[0]


def admissible(mask):
    return (not mask & CLEAN or bool(mask & WITNESS)) and (not mask & WITNESS or bool(mask & P2SH))


def enable(mask):
    if mask & CLEAN:
        mask |= WITNESS
    if mask & WITNESS:
        mask |= P2SH
    return mask


@dataclass(frozen=True)
class Case:
    path: str
    flags: int
    sig: bytes
    pub: bytes
    witness: tuple = ()
    expected: str | None = None

    def line(self):
        return " ".join([str(self.flags), str(AMOUNT)] +
                        [v.hex() or "-" for v in (self.sig, self.pub, *self.witness)])


def push(data):
    return script.CScriptOp.encode_op_pushdata(data)


def p2sh(redeem):
    return b"\xa9\x14" + script.hash160(redeem) + b"\x87"


def fixture_tx(pub):
    credit = messages.CTransaction()
    credit.version = 1
    credit.vin = [messages.CTxIn(messages.COutPoint(0, 0xffffffff), b"\x00\x00", 0xffffffff)]
    credit.vout = [messages.CTxOut(AMOUNT, pub)]
    spend = messages.CTransaction()
    spend.version = 1
    spend.vin = [messages.CTxIn(messages.COutPoint(credit.txid_int, 0), b"", 0xffffffff)]
    spend.vout = [messages.CTxOut(AMOUNT, b"")]
    return spend, credit.vout


@lru_cache(maxsize=128)
def opening(leaf, version=0xc0):
    tree = script.taproot_construct(XONLY, [("spend", leaf, version), (None, b"\x51")])
    control = bytes([version | tree.negflag]) + XONLY + tree.leaves["spend"].merklebranch
    return tree.scriptPubKey, control


def signed_cases():
    signer = key.ECKey()
    signer.set(SECRET, compressed=True)
    public = signer.get_pubkey().get_bytes()
    code = script.CScript(b"\x76\xa9\x14" + script.hash160(public) + b"\x88\xac")
    wpkh = b"\x00\x14" + script.hash160(public)
    wsh = b"\x00\x20" + hashlib.sha256(code).digest()
    for path, pub in (("legacy", code), ("p2sh", p2sh(code)), ("p2wpkh", wpkh),
                      ("p2sh-p2wpkh", p2sh(wpkh)), ("p2wsh", wsh), ("p2sh-p2wsh", p2sh(wsh))):
        tx, _ = fixture_tx(pub)
        if path in ("legacy", "p2sh"):
            digest, err = script.LegacySignatureHash(code, tx, 0, 1)
            assert err is None
            sig = signer.sign_ecdsa(digest, rfc6979=True) + b"\x01"
            yield Case(path, ALL, push(sig) + push(public) + (push(code) if path == "p2sh" else b""),
                       pub, expected="OK")
        else:
            digest = script.SegwitV0SignatureHash(code, tx, 0, 1, AMOUNT)
            sig = signer.sign_ecdsa(digest, rfc6979=True) + b"\x01"
            program = wsh if path.endswith("wsh") else wpkh
            witness = (sig, public, code) if path.endswith("wsh") else (sig, public)
            yield Case(path, ALL, push(program) if path.startswith("p2sh") else b"", pub, witness, "OK")

    leaf = push(XONLY) + b"\xac"
    pub, control = opening(leaf)
    tree = script.taproot_construct(XONLY, [("spend", leaf), (None, b"\x51")])
    tx, prev = fixture_tx(pub)
    for path in ("keypath", "scriptpath"):
        scriptpath = path == "scriptpath"
        secret = SECRET if scriptpath else key.tweak_add_privkey(SECRET, tree.tweak)
        for annex in (None, b"\x50\x01"):
            for mode in (0, 1, 2, 3, 0x81, 0x82, 0x83):
                digest = script.TaprootSignatureHash(tx, prev, mode, 0, scriptpath=scriptpath,
                                                     leaf_script=leaf, annex=annex, codeseparator_pos=0xffffffff)
                sig = key.sign_schnorr(secret, digest) + (bytes([mode]) if mode else b"")
                args = (sig, leaf, control) if scriptpath else (sig,)
                yield Case(path, ALL, b"", pub, args + ((annex,) if annex else ()), "OK")
                if mode == 0 and annex:
                    yield Case(path, ALL, b"", pub, (*args, b"\x50\x02"), "SCHNORR_SIG")


# Weight ordinary stack/numeric opcodes and pushes more often than disabled or
# unknown bytes. The raw-byte arm also produces malformed/truncated programs.
OPS = bytes.fromhex("0069515152535463766768757677787c82879394879aa6a8a9aaabacadaeb1b2ba")
WIDTHS = (0, 1, 2, 4, 5, 20, 32, 64, 75, 76, 80, 255, 256, 519, 520, 521)


def program(rng):
    mode = rng.randrange(5)
    if mode == 0:
        return rng.randbytes(rng.randrange(32))
    if mode == 1:
        return rng.choice((b"\x4c", b"\x4d\x10", b"\x4e\x01\x00", b"\x63\x51\x68",
                           b"\x51\x6b\x6c", b"\x51\x51\x93\x52\x87"))
    buf = bytearray()
    for _ in range(rng.randrange(1, 12)):
        if rng.randrange(4) == 0:
            buf.extend(push(rng.randbytes(rng.choice(WIDTHS))))
        else:
            buf.append(rng.choice(OPS))
    return bytes(buf)


def cases(seed, count):
    rng = random.Random(seed)
    for i in range(count):
        mask = enable(rng.getrandbits(21))
        path = i % 8
        active = i // 8 % 4 != 3
        body = program(rng)
        stack = tuple(rng.randbytes(rng.choice((0, 1, 2, 5, 32, 64))) for _ in range(rng.randrange(4)))
        if path == 0:
            yield Case("legacy", mask, b"".join(map(push, stack)), body)
        elif path == 1:
            yield Case("p2sh", mask | (P2SH if active else 0), b"".join(map(push, (*stack, body))), p2sh(body))
        elif path in (2, 3):
            redeem = b"\x00\x20" + hashlib.sha256(body).digest()
            nested = path == 3
            yield Case("p2sh-p2wsh" if nested else "p2wsh", mask | (P2SH | WITNESS if active else 0),
                       push(redeem) if nested else b"", p2sh(redeem) if nested else redeem, (*stack, body))
        elif path in (4, 5):
            flags = mask | (P2SH | WITNESS | TAPROOT if active else 0)
            annex = (b"\x50" + rng.randbytes(4),) if rng.randrange(2) else ()
            if path == 4:
                sig = rng.randbytes(rng.choice((0, 1, 63, 64, 65, 66)))
                yield Case("keypath", flags, b"", b"\x51\x20" + XONLY, (sig, *annex))
            else:
                version = rng.choice((0xc0, 0xc0, 0xc0, 0xc2))
                pub, control = opening(body, version)
                if rng.randrange(6) == 0:
                    control = control[:-1]
                yield Case("scriptpath", flags, b"", pub, (*stack, body, control, *annex))
        else:
            public = b"\x02" + XONLY
            redeem = b"\x00\x14" + script.hash160(public)
            nested = path == 7
            yield Case("p2sh-p2wpkh" if nested else "p2wpkh", mask | (P2SH | WITNESS if active else 0),
                       push(redeem) if nested else b"", p2sh(redeem) if nested else redeem,
                       (rng.randbytes(rng.randrange(74)), public))


def structured():
    yield from signed_cases()
    for opcode in range(256):
        yield Case("opcode-byte", ALL, b"", bytes([opcode]))
    for n in WIDTHS:
        data = b"\x11" * n
        for form in (push(data), b"\x4d" + n.to_bytes(2, "little") + data,
                     b"\x4e" + n.to_bytes(4, "little") + data):
            for mask in (0, ALL):
                yield Case("push", mask, b"", form + b"\x75\x51")
                if data:
                    yield Case("truncated-push", mask, b"", form[:-1])
    # Exercise each flag independently and its complement, after Core prerequisites.
    probes = (Case("legacy", 0, b"", b"\x4c\x01\x01"),
              Case("p2sh", 0, push(b"\x00"), p2sh(b"\x00")),
              Case("p2wsh", 0, b"", b"\x00\x20" + hashlib.sha256(b"\x51").digest(), (b"\x51",)))
    for i in range(21):
        for mask in (enable(1 << i), enable(ALL ^ (1 << i))):
            for probe in probes:
                yield replace(probe, flags=mask)


def flag_sweep(path):
    # Keep a stable input for each path across the entire mask space.
    leaf = b"\x4c\x01\x01"
    wsh = b"\x00\x20" + hashlib.sha256(leaf).digest()
    public = b"\x02" + XONLY
    wpkh = b"\x00\x14" + script.hash160(public)
    tap = b"\x51\x20" + XONLY
    probes = [
        Case("legacy", 0, b"", leaf),
        Case("p2sh", 0, push(leaf), p2sh(leaf)),
        Case("p2wsh", 0, b"", wsh, (leaf,)),
        Case("p2sh-p2wsh", 0, push(wsh), p2sh(wsh), (leaf,)),
        Case("p2wpkh", 0, b"", wpkh, (b"", public)),
        Case("p2sh-p2wpkh", 0, push(wpkh), p2sh(wpkh), (b"", public)),
        Case("keypath", 0, b"", tap, (b"",)),
        Case("scriptpath", 0, b"", tap, (leaf, b"\xc0")),
    ]
    selected = [probe for probe in probes if path in ("all", probe.path)]
    for mask in range(ALL + 1):
        if admissible(mask):
            for probe in selected:
                yield replace(probe, path="flags-" + probe.path, flags=mask)
