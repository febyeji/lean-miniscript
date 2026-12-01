# VerifyScript differential checks

Run these commands from the repository root on Linux with Python 3.12+,
CMake, a C++20 compiler, Boost headers, curl and the project Lean toolchain.

```sh
lake build core_differential
python3 scripts/core_differential/build_reference.py
python3 scripts/core_differential/compare.py --seed 341 --seed 379 --count 256
```

The builder verifies the SHA256 of the f13ae519 Core source archive, links
a small driver to Core's consensus library, and copies the pinned Python
test framework used to create signed fixtures. The CI cache holds the
executable and these Python helpers. To use a local copy of the same
codeload archive pass `--archive PATH` to the builder.

Both programs receive identical wire-order witness items, scriptSig,
scriptPubKey, amount and flag mask. They construct Core's one-input fixture
transaction. The C++ driver runs `VerifyScript`, including its calls to
`EvalScript`, with precomputed prevouts and a transaction signature
checker. Lean runs `verifyTransactionInput` on the typed executor.
The comparison checks the exact script error tag and the number of verdicts.

The short suite includes signed legacy, P2SH, native and nested P2WPKH and
P2WSH, Taproot key and script paths, all seven Taproot signature hash modes
with and without annexes, and a changed-annex signature check. The byte
cases cover 256 possible first opcodes and push length boundaries through
521 bytes. The generator mixes stack and arithmetic operations, pushes,
raw bytes, malformed scripts, flag subsets and alternate witness paths.

For a longer run, including all 1,048,576 admissible masks over the 21 flags:

```sh
python3 scripts/core_differential/compare.py --seed 1701 --seed 342 --count 8192 --all-flags
```

The exhaustive pass checks a fixed input for each of the eight spend paths
under every mask, for 8,388,608 comparisons. The Taproot probes reach
signature-size and control-block-size checks. The signed and seeded cases
exercise authenticated leaves and signature verification. A path name after
`--all-flags` runs one shard, for example `--all-flags p2wsh`. CLEANSTACK requires WITNESS,
and WITNESS requires P2SH. Each run stops at its first difference and prints
the two tags and the input line. Save that line to a file to replay it:

```sh
python3 scripts/core_differential/compare.py --replay case.txt
```

Each line contains a decimal mask and satoshi amount, followed by hex
scriptSig, scriptPubKey and zero or more witness elements. A dash encodes
one empty byte vector. The transaction template fixes version, locktime,
sequence, input index and outputs. [Core interpreter](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp),
[Core test transaction builders](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/test/util/transaction_utils.cpp).
