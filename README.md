<p align="center">
  <img src="assets/lean-miniscript-logo.svg" alt="lean-miniscript logo" width="180">
</p>

# lean-miniscript

Compile Bitcoin spending policies to Miniscript and verify generated witnesses in Lean.

## Quick start

Install the [pinned Lean toolchain](lean-toolchain). From the repository root,
compile a P2WSH policy that requires a signature and a 100-block relative timelock.

```sh
lake exe policy_cli -- compile \
  'and(pk(0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798),older(100))'
```

Run `lake build` to build all CLIs and check the proofs and tests.
For proof contributions, follow the [verification rules](AI_USAGE.md#verification-rules).

Import `LeanMiniscript` for the stable API or `LeanMiniscript.Experimental` for interfaces that may change.

## Verification

For every input, the typed Lean executor and the Lean model of Bitcoin Core's
`VerifyScript` return the same result, including the exact error.

For P2WSH and Tapscript, material satisfying the policy yields a bounded witness
that the model accepts if the compiler returns a sane fragment and the
[serialization, spend, and execution assumptions](docs/proof-gaps.md) hold.

CI checks for regressions against [Bitcoin Core's C++ interpreter](scripts/core_differential/README.md)
and [pinned test vectors](https://raw.githubusercontent.com/bitcoin/bitcoin/f13ae519de94394314cd63a27924b0998ac65d45/src/test/data/script_tests.json).
The proofs do not establish full Bitcoin consensus equivalence or cryptographic correctness.

Transaction APIs assume valid transactions and correct prevouts.
Private-key derivation uses variable-time arithmetic.

## License

[MIT](LICENSE)
