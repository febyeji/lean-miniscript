<p align="center">
  <img src="assets/lean-miniscript-logo.svg" alt="lean-miniscript logo" width="180">
</p>

# lean-miniscript

Lean models of Bitcoin Miniscript, Script, Taproot, descriptors, transactions, and PSBT, with proofs and checks against pinned fixtures.
Use the CLIs to compile spending policies, inspect and finalize PSBTs, and extract transactions.

## Build

Install the Lean version in [lean-toolchain](lean-toolchain), then build from the repository root.

```sh
lake build
```

This checks the library, proofs, and tests, and builds the CLIs below.

## Policy CLI

Parse a policy and print its canonical form.

```sh
lake exe policy_cli -- \
  'and(pk(0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798),older(100))'
```

Compile it for Tapscript. The default is P2WSH (`--context p2wsh`).

```sh
lake exe policy_cli -- compile --context tapscript \
  'and(pk(0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798),older(100))'
```

Output includes Miniscript, Script hex, script size, static opcode count, and stack bounds.

Print a descriptor's scriptPubKeys. `combo()` prints one per output. Use `--index N` to resolve `*` wildcards.

```sh
lake exe policy_cli -- descriptor \
  'combo(0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798)'
lake exe policy_cli -- --help
```

## PSBT CLI

Set the variables to your PSBT text and a descriptor with resolved keys.
Pass one zero-based `INDEX=DESCRIPTOR` for each input that still needs finalization.

```sh
lake exe psbt_cli -- inspect --encoding hex "$PSBT_HEX"
lake exe psbt_cli -- finalize "$SIGNED_PSBT_BASE64" "0=$DESCRIPTOR" \
  | lake exe psbt_cli -- extract -
```

The CLI reads Base64 by default. Use `--encoding hex` for hex input and `-` to read from stdin.

`inspect` shows which inputs are finalized. `finalize` prints a Base64 PSBT.
`extract` requires all inputs to be finalized and prints the transaction in hex.

After building, run the CLI checks with Python 3.

```sh
python3 scripts/test_psbt_cli.py
```

## Bitcoin Core fixture audit

Compare the model against the Bitcoin Core test cases pinned in [CI](.github/workflows/ci.yml).

```sh
curl --fail --location \
  https://raw.githubusercontent.com/bitcoin/bitcoin/f13ae519de94394314cd63a27924b0998ac65d45/src/test/data/script_tests.json \
  --output /tmp/script_tests.json
lake exe core_fixture_audit -- --show-details /tmp/script_tests.json
```

The command skips unsupported rows and succeeds if all compared rows match. CI requires all 1,258 tests to match.
Check `mismatched` and `unsupported` in the summary. Add `--show-unsupported` to inspect skipped rows.

## Equivalence checks

In Lean, the typed executor and the model of Core's VerifyScript return the same result.
If the compiler returns a sane fragment and the serialization, spend, and execution assumptions hold,
material satisfying the policy produces a final witness that passes the modeled verifier.
The [proof coverage audit](docs/proof-gaps.md) lists theorem hypotheses, remaining gaps, and their dependencies.

Fixture matches and obligation counts do not establish general Bitcoin consensus equivalence or cryptographic correctness.
Transaction-backed APIs assume valid transactions and correct prevout data. Private-key derivation uses variable-time arithmetic.

After `lake build`, run `bash scripts/recheck_proofs.sh` to replay the proof library in a fresh kernel environment and check its transitive axioms.
CI runs the axiom audit on every PR. See [AI_USAGE.md](AI_USAGE.md) for proof verification rules.

CI requires all five counts to be zero. Check the count even when the command succeeds.

```sh
lake env lean --run scripts/equivalence_obligations.lean
lake env lean --run scripts/script_equivalence_obligations.lean
lake env lean --run scripts/core_loop_fallbacks.lean
lake env lean --run scripts/miniscript_obligations.lean
lake env lean --run scripts/end_to_end_obligations.lean
```

The four scripts below count unproved obligations. Zero means every listed theorem has the expected type and uses only standard Lean axioms.
Add `--list` for individual results (`proved`, `missing`, or `sorry`). The end-to-end check names unexpected axioms directly.

| Script | Proof obligations |
| --- | --- |
| `equivalence_obligations.lean` | Agreement for each opcode and signature version |
| `script_equivalence_obligations.lean` | Script execution and VerifyScript agreement |
| `miniscript_obligations.lean` | Satisfaction, dissatisfaction, non-malleability, and resource limits for compiled P2WSH and Tapscript Miniscript under the modeled Core VerifyScript |
| `end_to_end_obligations.lean` | BIP143, [sighash invariance](docs/proof-gaps.md#sighash-invariance-across-two-transactions), transaction-input VerifyScript, PSBT finalization, native Taproot, and policy-to-VerifyScript theorems |

`core_loop_fallbacks.lean` counts instruction kinds whose representative scripts have no typed reading. Add `--list` to see `typed` or `fallback` for each kind.
`decodeTypedScript?_isSome` proves that every script has a typed reading, so the typed executor never runs the modeled Core raw loop.
The fallback check fails if a Script or VerifyScript obligation is unproved.

## Source

- [LeanMiniscript.lean](LeanMiniscript.lean) — stable library exports
- [LeanMiniscript/Experimental.lean](LeanMiniscript/Experimental.lean) — extraction and proof modules under active development
- [LeanMiniscript/Conformance/](LeanMiniscript/Conformance/) — cross-module checks
- [scripts/](scripts/) — fixture generators and CLI checks

## License

[MIT](LICENSE)
