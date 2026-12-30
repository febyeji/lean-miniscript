# VerifyScript proof coverage

Audit baseline: `dc5a7b2`, after PRs #215–#218. The target is equality of
the Lean executor and the Lean translation of Core's VerifyScript for every
input, followed by guarantees for compiled Miniscript. The pinned C++
interpreter supplies the reference when reviewing that translation.

## Comparison with the pinned C++ interpreter

CI builds Bitcoin Core f13ae519's consensus library and compares exact
`VerifyScript` error tags with `verifyTransactionInput` on the same
one-input fixture transactions. Two fixed seeds and structured cases cover
BASE, P2SH, native and wrapped v0 programs, and both Taproot paths.
The manual run also checks each of the 1,048,576 Core-admissible flag
masks on a fixed input for each of the eight spend paths. These tests sample the translation
boundary. The universal equality theorem below relates the two Lean
implementations. [Build, generation and replay](../scripts/core_differential/README.md).

## What the current theorems quantify over

| Axis | Checked statement at the baseline |
| --- | --- |
| Script bytes and flags | `coreVerifyScript_eq_typedVerifyScript` equates the full `Except` results for arbitrary scriptSig, scriptPubKey, witness, `CoreVerificationFlags`, `TxContext`, script oracle family and key-path checker. Both sides use `verifyScriptWith`. This includes bare and P2SH scripts, P2WPKH and P2WSH, both native and nested, and both native Taproot paths. `scriptExecutionAgreement` covers malformed bytes, error order and executed code separators in all three signature versions. |
| Flag domain | The Lean boundary enables P2SH and WITNESS when CLEANSTACK is set. Pinned Core asserts that CLEANSTACK implies P2SH and WITNESS, and that WITNESS implies P2SH. Comparing to a C++ call requires its flag preconditions. |
| Taproot dispatch | Both sides share annex removal, control-block verification, unknown-leaf policy and the OP_SUCCESS scan before stack checks. `verifyNativeTaprootTransaction_keyPath_iff` includes an optional tagged annex. At a committed 0xc0 Miniscript leaf, generated acceptance and argument recovery also cover a fixed optional tagged annex. |
| Signature inputs | `legacySignatureHash`, `witnessV0SignatureHash` and `taprootSignatureHash` compute transaction digests. `taprootSignatureHash_of_message` relates the hash to the implementation's own message. Existing vectors cover concrete transactions. The general executor theorem lets callers supply ECDSA, Schnorr, hashes and the key-path verdict. `CryptoOracle.RefinesModel` is a premise of the compiled-spend theorems. |
| Script resources | Script execution enforces the 1,000-element combined stack limit, 520-byte element limit, and BASE/v0 limits of 201 operations and 10,000 script bytes. Tapscript starts with serialized witness size plus 50, charging 50 per executed nonempty signature check. OP_SUCCESS bypasses normal execution on the permitted path. `CompiledResourceLimits` covers generated witnesses under the compiled-spend premises. Transaction and block sigop cost accounting is a separate layer. |
| Policy and Miniscript | `compilePolicyChecked_isSome` covers well-formed policies. The checked result carries its type. Both compilers preserve policy evaluation, including thresholds. For sane outputs, `PolicyCoreSatisfaction` relates material to generated, bounded, accepted witnesses under `CompiledScriptRun`. Dissatisfaction needs a dissatisfiable fragment and a generated dissatisfaction. Uniqueness fixes the spend and assumes `ThirdPartyWitness`, local hash-slot recovery and, for P2WSH, preimage/signature disjointness. |
| Legacy Miniscript | `ScriptContext` has P2WSH and Tapscript constructors. PSBT supports legacy descriptor checks and nested P2SH-P2WSH. General BASE/bare and P2SH Miniscript types, satisfaction, uniqueness and resource obligations would extend the current BIP379 contexts. |
| CI | Five counters check the listed propositions or fallback cases. The theorem audits use Lean's transitive `collectAxioms`, the operation behind `#print axioms`. At the baseline a new theorem outside those dependency graphs can escape the allowlist. |

Sources: [whole-script agreement](../LeanMiniscript/Extraction/ScriptEquivalenceProofs.lean),
[witness dispatch](../LeanMiniscript/Extraction/BitcoinCoreWitness.lean),
[native Taproot](../LeanMiniscript/Extraction/TaprootTransactionProofs.lean),
[compiled spend and recovery premises](../LeanMiniscript/Extraction/MiniscriptCompilation.lean),
[policy compiler proofs](../LeanMiniscript/Policy/CompilerProofs.lean),
[policy-to-Core statements](../LeanMiniscript/Extraction/PolicyCoreProofs.lean),
[pinned Core VerifyScript](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp#L2012-L2131).

## Open work in priority order at the baseline

Estimates describe reviewable proof work. Small fits one focused change,
medium needs a new specification or adapter and its proof, and large spans
several changes.

| Rank | Gap and deliverable | Size | Dependencies |
| --- | --- | --- | --- |
| 1 | Extend the axiom gate from the obligation lists to the entire proof library and its project dependencies. | Small | Built proof modules and Lean's axiom collector |
| 2 | Prove witness-v0 sighash against the BIP143 field sequence, including undefined base modes, ANYONECANPAY and SINGLE without an output. | Medium | Transaction serialization and SHA256 primitive |
| 3 | State VerifyScript agreement on a transaction input, using its scriptSig, the indexed prevout script and amount, and concrete signature checkers across BASE, v0 and Taproot. Account for setup failures. | Medium | Raw/typed agreement, existing transaction hashes and pure Lean ECDSA/Schnorr |
| 4 | Prove BASE signing serialization against Core's transaction signature serializer, including SINGLE's constant digest, malformed scriptCode and separator removal. | Large | Legacy GetOp cursor, FindAndDelete and transaction wire serialization |
| 5 | Prove BIP341/342 signing-message agreement for key and script paths, including amount, annex, leaf, hash type and the last executed separator. | Large | Tagged hashing, component serialization and spent-output alignment |
| 6 | Characterize native transaction script-path verdicts for annexes, upgradeable leaves and OP_SUCCESS, including policy errors. | Medium | Native dispatch, authenticated control block, scanning and serialized witness budget |
| 7 | Relate shared boundary code to an independently stated VerifyScript decision relation over Core-valid flags. | Large | Flag admissibility and branch-specific success and failure inversions |
| 8 | Relate concrete ECDSA, Schnorr and hash primitives to independent specifications. Derive transaction-specific material hypotheses where possible. | Large | Curve arithmetic, encoding, sighashes and explicit cryptographic assumptions for witness recovery |
| 9 | Extend Miniscript guarantees to legacy/bare and P2SH if these are required compiler targets. | Large | New context rules, scriptSig/redeem serialization, legacy signatures and resource limits |
| 10 | Specify transaction/block sigop cost if the scope grows beyond per-input VerifyScript. | Large | Counting in scriptPubKeys, redeem scripts and v0 witness programs, transaction/block aggregation |

The baseline tracks 207 opcode/version obligations, nine script/boundary
obligations and eight compiled Miniscript obligations. Core's 1,258 fixtures
and the 32 PSBT CLI cases are executable regression checks.

## Progress since the baseline

- Rank 1 landed in #219. CI runs `collectAxioms` over all project declarations
  imported by the proof library. `scripts/recheck_proofs.sh` also replays the
  library and its imports in a fresh kernel environment.
- Rank 2 is covered by `Bip143.witnessV0SignatureHash_eq`. It equates the
  executable result, including input validation errors, to double SHA256 over
  the ten BIP143 fields. The statement quantifies over the amount, scriptCode,
  transaction, input index and all 32 hash-type bits. SHA256, CompactSize and
  the low-level wire serializers are shared primitives.
  [Lean theorem](../LeanMiniscript/Bitcoin/Bip143Proofs.lean),
  [BIP143](https://bips.dev/143/),
  [pinned Core SignatureHash](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp#L1633-L1684).
- Rank 3 is covered by `verifyTransactionInput_eq_core` and
  `verifyTransactionInput_ok_iff`. They identify the indexed scriptSig,
  prevout script and amount and use concrete ECDSA, Schnorr and hashing
  functions. A failed context construction and a VerifyScript rejection
  carry distinct errors. The entry point requires one caller-supplied prevout
  per transaction input, a uint32 input index in range and 32-byte outpoint
  hashes, including for BASE spends. The caller supplies the witness and
  establishes prevout provenance. The fixture theorem identifies the result for every
  credit/spend pair built by the Core fixture harness.
  [Transaction verification proofs](../LeanMiniscript/Extraction/TransactionVerificationProofs.lean).
- Rank 4 is covered by `LegacySigning.legacySigningData_eq` and
  `legacySignatureHash_eq`. The independent field specification agrees on
  the preimage bytes, the SINGLE constant and validation errors for every
  32-bit hash type. `serializeLegacyScriptCode_eq` counts separator opcodes
  at decoded boundaries and preserves the failed GetOp cursor for a truncated
  push. The input scriptCode is the suffix after the opcode's FindAndDelete
  processing. [BASE proofs](../LeanMiniscript/Bitcoin/LegacySigningProofs.lean),
  [Core serializer](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp#L1264-L1355).
- Rank 5 is covered by `Bip341.taprootSignatureMessage_eq` and
  `taprootSignatureHash_eq`. The field specification includes epoch zero,
  DEFAULT and all six explicit modes, aggregate and current input fields,
  SINGLE output selection, annex hashing and the BIP342 extension. Both
  sides use the same transaction-shape validation, low-level wire encoders
  and cryptographic primitives. `signatureHashFor_tapscript_message` ties
  the typed opcode's request and last separator position to these fields.
  [Signing proofs](../LeanMiniscript/Bitcoin/Bip341Proofs.lean),
  [BIP341](https://bips.dev/341/), [BIP342](https://bips.dev/342/).
- Rank 6 is covered by `taprootWitness_cases`,
  `verifyNativeTaprootTransaction_scriptPath_eq` and
  `verifyNativeTaprootTransaction_tapscript_scan`. Every wire witness is
  empty, key-path or script-path after optional annex removal. At an active
  native P2TR output with a truthy 32-byte program, empty scriptSig and a
  valid transaction context, the script-path equation returns the exact
  control-size or commitment error, the upgrade policy verdict for a future
  leaf, or execution for a committed 0xc0 leaf. The annex contributes to the
  original witness budget and signing context. An inductive scan specifies
  the first decoded OP_SUCCESS or BAD_OPCODE read failure. Reaching the end selects the
  initial stack checks and ordinary script execution.
  [Transaction verdicts](../LeanMiniscript/Extraction/TaprootScriptPathProofs.lean),
  [scan equivalence](../LeanMiniscript/Extraction/TapscriptScanProofs.lean),
  [Core scan and stack checks](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp#L1842-L1880),
  [Core annex and leaf dispatch](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/script/interpreter.cpp#L1957-L2001).

## Round 3 results

1. **Independent VerifyScript boundary, rank 7 (proved).** On Core-admissible
   flags, `VerifyBoundary.coreVerifyScript_iff` and `typedVerifyScript_iff`
   relate each result to a first-error judgment for scriptSig, scriptPubKey,
   redeem and native/wrapped witness execution. Its rule tree selects the
   first terminal error or the next execution premise. It shares the byte
   recognizers and the witness-program verifier with the translation.
   `nativeTaproot_iff` connects the native transaction verdicts to this judgment.
   [Boundary rules and proofs](../LeanMiniscript/Extraction/VerifyScriptBoundaryProofs.lean).
2. **Legacy signature deletion (proved).** `LegacyDeletion.coreFindAndDelete_eq`
   matches a byte-boundary specification for every needle, including the
   empty needle and an undecodable suffix. `removeSignatures_eq` covers
   multiple occurrences and repeated signatures. `transactionCheck_afterDeletion`
   connects active BASE CHECKSIG, CHECKMULTISIG and their VERIFY forms to
   the rank 4 signing fields or the earlier CONST_SCRIPTCODE error.
   `runtimeStep_afterDeletion` orders the operation charge, the deletion
   check and the opcode run using those signing fields. It takes the reached
   opcode's post-separator offset and decoded frame.
   [Deletion and signing proofs](../LeanMiniscript/Extraction/LegacySignatureDeletionProofs.lean).
3. **BIP340 signature checker, part of rank 8 (proved).** `Bip340.verify_iff`
   equates executable verification to positional big-endian parsing, the
   x-only lift, coordinate/scalar bounds and a finite even-Y result with
   the signed x-coordinate. The equation uses the executable group operations
   for sG + (n−e)P and tagged SHA256 for the challenge. `keyPathChecker_iff`,
   `nativeKeyPath_iff` and `tapscriptCheck_iff` connect it to the rank 5
   signing fields, including the annex and the last executed separator.
   The script opcode theorem covers current-version 32-byte keys.
   [BIP340 proofs](../LeanMiniscript/Bitcoin/Bip340Proofs.lean),
   [transaction checker proofs](../LeanMiniscript/Extraction/Bip340TransactionProofs.lean),
   [BIP340](https://bips.dev/340/).

## Round 4 results

1. **secp256k1 arithmetic (partial, rank 8).** `powMod_eq` proves binary
   modular exponentiation for all natural bases, exponents and moduli.
   `pointAdd_encode` and `pointMul_eq_iff` relate the executable arithmetic
   to chord and tangent formulas and binary scalar multiplication in
   `Fin field`. The generator and every parsed BIP340 key satisfy the cubic.
   `schnorr_iff` states verification using these operations. The slope
   denominators use the specified Fermat exponent. `sum_onCurve` proves a
   finite sum stays on the cubic when that power inverts its denominator.
   Field primality, its
   inverse law, global curve closure, associativity, lift uniqueness and
   the subgroup order remain open.
   [Affine proofs](../LeanMiniscript/Bitcoin/Secp256k1AffineProofs.lean).
2. **ECDSA checks (rank 8).** `DerPolicy.strict_iff` specifies the two
   minimally encoded signed DER INTEGERs and the trailing hash-type byte.
   `low_iff` includes the scalar-overflow case, and `check_eq` preserves
   the flag-dependent error order. `EcdsaSpec.parsePublicKey_iff`
   covers compressed keys, uncompressed keys and parity-consistent hybrid
   keys. `verify_iff` relates every verdict to two affine multiples and
   the finite sum's x-coordinate modulo the group order. The permissive
   DER parser supplies the scalar pair and the inverse uses the Fermat
   exponent. `EcdsaTransaction.check_iff` and `opcodeChecks_eq` apply
   this equation to the BASE and BIP143 signing fields for every reached
   CHECKSIG and CHECKMULTISIG candidate.
   [DER policy](../LeanMiniscript/Script/DerPolicyProofs.lean),
   [SEC and ECDSA](../LeanMiniscript/Bitcoin/EcdsaProofs.lean),
   [transaction checks](../LeanMiniscript/Extraction/EcdsaTransactionProofs.lean).
   Under BIP66, `StrictDer.parseLaxDER_eq` recovers the positional R and S
   values after stripping the hash-type byte. It returns (0,0) if either
   reaches the order. `StrictDer.verify_iff` states the verification
   equation directly in terms of those two payloads and `low_iff_parsed`
   relates LOW_S to the actual parsed scalar.
   [Strict scalar recovery](../LeanMiniscript/Bitcoin/StrictDerScalarProofs.lean).

3. **Hash and wire primitives (rank 8).** `HashBlocks.padding_eq` gives
   the marker, zero bytes and length field for either byte order, and
   `padding_blocks` proves the exact block count. `Sha256.schedule_word`
   connects each of the 64 schedule slots to the FIPS 180-4 recurrence.
   `round_eq`, `compress_eq` and `hash_eq` cover the registers, feed-forward,
   arbitrary byte-aligned inputs and big-endian digest. `double_eq` and
   `tagged_eq` carry that result into transaction signing.
   `Ripemd160.hash_eq` covers little-endian input words, both 80-round
   lanes and their final combination against the designers' pseudocode.
   `Ripemd160.hash160_eq` composes both independent digest specifications.
   The SHA256 standard domain is fewer than 2^64 bits. Both Lean functions
   write the low 64 bits of the length for larger inputs.
   [Hash block proofs](../LeanMiniscript/Bitcoin/HashBlockProofs.lean),
   [SHA256](../LeanMiniscript/Bitcoin/Sha256Proofs.lean),
   [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf),
   [RIPEMD160](../LeanMiniscript/Bitcoin/Ripemd160Proofs.lean),
   [designers' pseudocode](https://homes.esat.kuleuven.be/~bosselae/ripemd/rmd160.txt).
   `Wire.unsignedLE_eq` gives each positional base-256 digit.
   `compactSize_eq` gives the canonical prefix throughout the uint64 domain,
   and `readSize_iff` characterizes the bytes consumed and the unread suffix.
   The byte-vector, witness, outpoint, input, output and non-witness
   transaction serializers agree with concatenations of those wire fields.
   [Wire proofs](../LeanMiniscript/Bitcoin/WirePrimitiveProofs.lean).

## Round 5

1. **Coordinate and scalar fields (rank 8).** The Lucas–Pratt trees have
   80 distinct nodes. Every node checks the complete factorization of its
   predecessor and the modular powers required for a full-order witness.
   The root witnesses are 3 for p and 7 for n. `field_prime` and
   `order_prime` exclude every proper divisor greater than one.
   `field_fermat` and `order_fermat` apply to every nonzero canonical
   residue. `field_inverse` and `order_inverse` identify the executable
   modular powers used in slope and ECDSA verification with their inverses.
   [Certificate criterion](../LeanMiniscript/Bitcoin/LucasCertificate.lean),
   [checked certificates](../LeanMiniscript/Bitcoin/Secp256k1PrimeProofs.lean).

2. **Curve arithmetic and x-only lift (rank 8).** Affine addition is
   closed and commutative on the curve, and binary multiples stay on it.
   `parsesKey_iff_even_point` characterizes BIP340 parsing by the canonical
   even point at the encoded x. `even_y_unique` proves uniqueness, and
   `y_ne_zero` excludes a finite point of order two by the cubic-residue
   test for −7. Jacobian doubling and mixed addition represent their
   affine counterparts, including infinity, tangents and vertical lines.
   `multiple_iff` identifies Jacobian double-and-add with the affine
   scalar chain. The BIP340 and ECDSA equations accept these same
   Jacobian representatives. A kernel computation of Z and the
   representation theorem give `pointMul generator order = none`.
   [Affine and lift proofs](../LeanMiniscript/Bitcoin/Secp256k1CurveProofs.lean),
   [Jacobian arithmetic and checker equations](../LeanMiniscript/Bitcoin/Secp256k1JacobianProofs.lean).

3. **Permissive DER (rank 8).** `LaxDer.parse_iff` and `reject_iff`
   characterize the result on every byte string. Long INTEGER lengths
   skip exactly their leading zeroes and admit up to three significant
   octets. Both payloads must fit; sequence lengths and trailing bytes
   follow Core's historical framing. Scalar overflow yields (0,0).
   `strict_subset` recovers the strict BIP66 scalar pair after removing
   the hash-type byte. `verify_iff` uses this grammar in the ECDSA checker.
   [DER grammar and proofs](../LeanMiniscript/Bitcoin/LaxDerProofs.lean),
   [pinned Core parser](https://github.com/bitcoin/bitcoin/blob/f13ae519de94394314cd63a27924b0998ac65d45/src/pubkey.cpp).

## Round 6

1. **Proof-only Mathlib dependency.** The checked Lucas certificates imply
   Mathlib's `Nat.Prime` for p and n. CI checks the executable facade and
   the four CLI import closures for Mathlib. The axiom audit selects each
   declaration by its project module and checks the axioms of the entire
   proof term, including lemmas imported from Mathlib.
   [Prime bridge](../LeanMiniscript/Bitcoin/Secp256k1MathlibProofs.lean),
   [runtime import check](../scripts/runtime_imports.lean).
2. **Affine group (rank 8, proved).** Every finite point on the cubic is
   nonsingular because its y coordinate is nonzero and p is odd.
   `coordinates_add` matches every branch of the Weierstrass group law.
   `affine_add_assoc` proves associativity on all on-curve triples,
   including infinity. `multiple_iff` and `pointMul_group` identify the
   binary chain and executable multiplication with the group action.
   [Group transfer and checker equations](../LeanMiniscript/Bitcoin/Secp256k1GroupProofs.lean).
3. **Generator order and cofactor (rank 8, proved).** The nonzero generator
   is killed by n, so its order divides the certified prime n and equals
   n. Encoding a finite point by x and the parity of y bounds the number
   of group elements by 2p+1 < 3n. A group of even order would have a
   point of order two, whose y would have to vanish. Thus the only
   possible multiple of n is n itself. `card_curve` and `generator_spans`
   give cofactor one and membership for every parsed BIP340 and SEC key.
   Schnorr verification now uses sG − eP, and ECDSA uses inversion in
   `ZMod order`. These equations apply to the transaction checkers for
   BASE, witness v0, Taproot key path and current-version Tapscript keys.
   [Order and signature equations](../LeanMiniscript/Bitcoin/Secp256k1SubgroupProofs.lean),
   [transaction checker specializations](../LeanMiniscript/Extraction/GroupSignatureProofs.lean).

## Round 7

1. **Independent per-input boundary (rank 7).** `core_decides` and
   `typed_decides` characterize every first-error verdict on Core-admissible
   flags. The decision tree reads a complete push-only GetOp sequence, the
   23-byte P2SH template, the BIP141 version and length, and the exact
   scriptSig push for a wrapped program. Witness rules cover both v0 widths,
   native and wrapped v1, the native anchor, future programs, annexes, leaf
   versions, OP_SUCCESS and the witness stack limits. P2WSH commitment uses
   the independently specified SHA256 digest. `native_decides` includes
   output-shape and signing-context errors. GetOp, EvalScript, Taproot
   control-block verification and the key-path checker are the component
   interfaces of these rules.
   [Byte predicates](../LeanMiniscript/Extraction/BoundaryByteProofs.lean),
   [witness rules](../LeanMiniscript/Extraction/WitnessProgramJudgment.lean),
   [boundary judgments](../LeanMiniscript/Extraction/IndependentBoundaryProofs.lean).
2. **Witness recovery on a fixed transaction (rank 8).** For a published
   satisfaction and a candidate witness, three executable checks decide
   the disclosure, hash-slot and P2WSH signature-role premises. Their
   equivalences require agreement with the abstract model only on the
   listed bytes, keys and locks. The transaction checker uses BIP143/ECDSA
   or BIP341/342/Schnorr for signatures and the SHA256/RIPEMD160
   specifications for all four hash kinds. Searching disclosed bytes
   recovers each supplied slot when it has a unique disclosed opening.
   Under DER enforcement, a supplied opening outside the BIP66 grammar
   is disjoint from all accepted ECDSA signatures. `transaction_unique`
   applies to the indexed input and amount, with the existing
   `CompiledScriptRun` assumption.
   [Material checks and transaction theorem](../LeanMiniscript/Extraction/WitnessMaterialProofs.lean).

   For a fixed pair of witnesses these checks can be evaluated. For
   arbitrary third parties the security premises are stronger. Each
   accepted signature byte string must come from the disclosure, and
   each must verify for at most one distinct fragment key. This includes
   alternate encodings and signatures made by a party with signing
   authority. Undisclosed hash targets need preimage secrecy. For targets
   with a known opening (including HASH160 of a known key), alternative
   openings require a second preimage. Supplier lookup completeness is a
   separate input condition. An ECDSA signature and a 32-byte preimage
   can have the same length, so a reusable opening that passes DER needs
   a transaction-specific check. The proofs establish no computational
   hardness bound.
3. **Legacy scriptSig framing (rank 9, serialization and execution).**
   `decode_bare` and `decode_redeem` recover the finalizer's ordered
   argument pushes, with the redeem script last for P2SH. Each push is
   read at its exact GetOp boundary and contributes zero counted operations.
   `execute_scriptSig` gives the complete BASE scriptSig verdict for any
   flags and payloads below 65,536 bytes. The PSBT encoder uses PUSHDATA2
   for lengths above 255. Execution checks the script's 10,000-byte limit,
   then each element's 520-byte limit, MINIMALDATA and stack depth in
   order. Successful pushes produce the reversed argument stack.
   `oversized_redeem` proves the first error when an oversized P2SH redeem
   push is reached. Bare scriptPubKey execution has no redeem push.
   [Legacy framing and execution](../LeanMiniscript/Psbt/LegacyScriptSigProofs.lean).

## Legacy and bare extension outside BIP379

The project uses rust-miniscript at `adf262b349c2837d6e3368c3e057568710c442c8`
for its Legacy (P2SH) and BareCtx profile. `Legacy.compile?` accepts a
resolved core fragment when its legacy constructor and SEC key checks pass,
its correctness type is B, its compiled byte length fits the target and
its estimated satisfaction uses at most 201 operations. The script limit
is 520 bytes for P2SH and 10,000 for bare. The profile excludes
`d:`, `or_i` and `multi_a` throughout the tree. Bare standardness adds
the top-level PK, PKH or multisig template with at most three keys.
`compile_iff` and `standardBare_iff` describe both entry points.
[Pinned context rules](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/context.rs),
[compiler](../LeanMiniscript/Miniscript/LegacyContext.lean),
[compiler proofs](../LeanMiniscript/Miniscript/LegacyContextProofs.lean).

The correctness derivation reuses the pre-Tapscript B/V/K/W type table.
The legacy profile validates uncompressed and compressed SEC points
independently of P2WSH key restrictions. The AST has no distinct
`RawPkH` or `SortedMulti` node. The checked operation estimate uses this
project's satisfaction path analysis. Upstream's maximum satisfaction
scriptSig-size estimator and its full sanity analysis are separate work.
The existing descriptor compiler retains its own validation and the
finalizer's single-byte vector pushes retain their MINIMALDATA behavior.
These differences matter when comparing accepted inputs with Rust.

| Outside BIP379, rust-miniscript adf262b | Bare | P2SH |
| --- | ---: | ---: |
| All checked fragment families | 4/4 | 4/4 |
| Pay-to-public-key, `c:pk_k`, compressed and uncompressed SEC | 4/4 | 4/4 |
| Pay-to-public-key-hash, `c:pk_h`, compressed and uncompressed SEC | 4/4 | 4/4 |
| `multi(k, keys)`, 1 ≤ k ≤ key count ≤ 20 | 4/4 | 4/4 |
| Nested `and_v(v:pk, ...)` ending in PK, any admitted length | 4/4 | 4/4 |
| `thresh(k,pk(K₁),s:pk(K₂),…)`, any admitted threshold and key count | 4/4 | 4/4 |
| Short-circuit key choice `or_d(pk(K₁),…pk(Kₙ))` | 4/4 | 4/4 |

Each row counts satisfaction, dissatisfaction, standard canonical scriptSig
uniqueness and resource limits. The existing P2WSH and Tapscript suite
remains 8/8. CI checks the target, fragment domain, property and axioms of
every registered legacy proof. [Legacy obligation counter](../scripts/legacy_miniscript_obligations.lean).

The whole-profile P2SH theorem `p2shStandardCanonicalNonMalleability`
recovers the generated argument vector from any independently supplied
competitor satisfying the spend contract. `typed_competing_recovery` identifies
its consumed prefix above any preserved stack suffix. The proof follows the B/V/K/W
type derivation through each executed child, including every threshold
position. A forced false row requires a checked signature. When a parent
selects an expressive dissatisfaction and excludes signatures for that
subtree, the competing arguments equal that dissatisfaction.

- **Execution.** `Spend.verdict` accepts the competitor on the fixed
  transaction, input and redeem script. `Run` requires enabled P2SH,
  CLTV and CSV, duplicate-free keys, the root's signed and nonmalleable
  modifiers and valid generator material. Under the uniqueness claim's
  CONST_SCRIPTCODE flag, the supplied signature pushes and OP_0 have zero
  deletions.
- **Standardness.** Both spends satisfy `StandardCanonical`, including
  the 1,650-byte scriptSig limit and CLEANSTACK, MINIMALDATA, STRICTENC,
  LOW_S, NULLDUMMY, NULLFAIL and CONST_SCRIPTCODE.
- **Encoding and disclosure.** Both argument vectors satisfy `Spend.Framed`
  and use the same canonical push serializer and redeem script. `Reuse`
  supplies signature disclosure and key uniqueness, preimage and PKH
  binding, and separation of signature and preimage roles. The conclusion
  equates the two complete scriptSig byte arrays.
  [Spend contracts](../LeanMiniscript/Extraction/LegacySpendObligations.lean),
  [whole-profile proof](../LeanMiniscript/Extraction/LegacyP2SHUniquenessProofs.lean).

`canonical_base_verdict` reduces a framed spend of an ordinary BASE script
to the actual fragment execution, its truth value and CLEANSTACK. P2SH
restores the argument stack after comparing the concrete HASH160 of the
redeem script. The comparison temporarily needs two stack slots above the
arguments. The transaction PK proof covers FindAndDelete, CONST_SCRIPTCODE,
the BASE signing fields and the ECDSA checker under the spend's DER flags.
For an empty signature or a BIP66-sized signature the PK scriptSig is at
most 142 bytes, including the redeem push when present.
[Spend boundary](../LeanMiniscript/Extraction/LegacySpendProofs.lean),
[PK execution](../LeanMiniscript/Extraction/LegacyKeySpendProofs.lean).

The four PK proofs use the same transaction and input for generation and
verification. The run contract requires supplied signatures to validate,
the selected encodings to pass and the CONST_SCRIPTCODE guard to hold for
the supplied or empty signature. The resource claim concerns
generated, framed arguments. Uniqueness fixes the redeem script and the
PSBT push serializer for both candidates. It requires standardness,
including CLEANSTACK, and disclosure of any valid signature the competitor
can reuse. CLEANSTACK rules out extra unused arguments. These are explicit
premises of the theorem. [Spend contracts](../LeanMiniscript/Extraction/LegacySpendObligations.lean),
[PK obligations](../LeanMiniscript/Extraction/LegacySpendObligationProofs.lean).

The PKH obligations recover the committed key using the spend's fixed HASH160
opening. Under STRICTENC a disclosed SEC key cannot occupy the signature
slot. The successful competitor therefore discloses the generated signature,
and CLEANSTACK rules out a tail. The satisfaction and dissatisfaction proofs
use the transaction's BASE scriptCode and flag-dependent ECDSA parser.
Standard-sized generated scriptSigs fit in 166 bytes, including a P2SH redeem
push. [PKH obligations](../LeanMiniscript/Extraction/LegacyKeyHashObligationProofs.lean).

For `multi`, the BASE executor pushes both counts and the SEC keys, removes
every supplied signature from the original scriptCode, and checks signatures
in top-first order. The generator's exact-count trace supplies an ordered
subsequence of keys. Under NULLDUMMY and CLEANSTACK an accepted competitor
has exactly the empty dummy and the threshold number of signatures. Disclosure,
single-key validity and distinct script keys fix their order and bytes.
Consensus satisfaction and dissatisfaction also cover the lax DER checker.
[Multisig execution](../LeanMiniscript/Extraction/LegacyMultiSpendProofs.lean),
[obligations](../LeanMiniscript/Extraction/LegacyMultiObligationProofs.lean).

For the checked legacy compiler, raw satisfaction candidates exist exactly
when the fragment is structurally satisfiable with the supplied keys,
preimages and timelocks. Every `d`-typed fragment has a raw dissatisfaction.
The proofs include the children of threshold lists. Either usable generated
projection meets its structural argument-count bound. All compiled pushes are
at most 65 bytes, so the raw BASE executor agrees with the source instruction
loop on every initial stack, including scriptCode deletion and first errors.
These facts apply to every admitted composition. A raw candidate may have
DONTUSE status. Candidate existence and byte/loop agreement each fall short
of an on-chain verdict for a generated witness.
[Whole-fragment proofs](../LeanMiniscript/Extraction/LegacyCompiledFragmentProofs.lean).

All four spend claims hold across the standard bare template compiler.
The whole bare uniqueness obligation already requires the standard template
through the competitor policy, so that theorem also counts for the consensus
compiler. The other three bare obligations quantify over its wider domain.
[Standard bare proofs](../LeanMiniscript/Extraction/LegacyBareProfileProofs.lean).

Across both checked legacy profiles a compiled fragment cannot match the
P2SH or witness-program byte patterns. P2SH requires OP_HASH160 at the head.
A witness program requires two literal pushes and no opcode, which the type
and compiler induction rule out. The canonical spend therefore runs the
entire BASE program on its arguments. Child execution composes with the
parent scriptCode, both stacks, open conditions and operation count, and
preserves the first error. The transaction oracle agrees with the independent
ECDSA and hash functions for every scriptCode selected by FindAndDelete.
[Compiled BASE spend](../LeanMiniscript/Extraction/LegacyOrdinaryScriptProofs.lean).

For nested `and_v(v:pk, ...)` chains ending in PK, the generator yields
one signature per key in consumption order. The compiler's 201-op limit
bounds both the number of CHECKSIGVERIFY/CHECKSIG operations and the peak
stack depth. Induction on the chain proves the final Boolean for either
generated projection. Under the canonical policy, CLEANSTACK removes any
extra arguments, CONST_SCRIPTCODE fixes the signed script, and disclosure
plus unique-key validity identifies each competing signature. Both targets
use the same four obligation statements as the PK, PKH and multisig rows.
For a nonempty conjunction the standard bare template excludes the
competitor by policy. The P2SH uniqueness theorem admits those scripts.
[Key conjunction proofs](../LeanMiniscript/Extraction/LegacyConjunctionProofs.lean).

Across the whole checked profile, the nonmalleability and signature
modifiers `m` and `s` imply that a structurally satisfiable fragment
produces a *final* signed witness. Under `m` and `e` it produces a usable
dissatisfaction. These results cover all threshold children and do not
require P2WSH key widths. For a fixed BASE input, `checkedEnv` filters
signatures by encoding, deletion and the transaction ECDSA equation and
preimages by size and digest. A finite check covers empty signatures and
negative hash rows. This supplies the legacy run's cryptographic premises
for the conservative screen. The deletion-aware screen preserves both
candidate rows of an already valid run.
[Checked material and availability](../LeanMiniscript/Extraction/LegacyCandidateMaterialProofs.lean).

For `thresh(k,pk(K₁),s:pk(K₂),…)`, each selected child contributes a
transaction-valid signature or the empty vector. BASE consumes the signatures
in key order and accumulates their Boolean results with `OP_ADD`. The count
is exactly k on a usable satisfaction and zero on a usable dissatisfaction.
With n keys the redeem program charges 3(n−1)+2 operations. The compiler's
201-op limit therefore also bounds the intermediate stack and keeps every
intermediate sum within the four-byte Script-number domain. Both scriptSig
framings use the compiled-spend theorem. For P2SH, CLEANSTACK fixes the
number of competing slots. NULLFAIL forces a failed CHECKSIG slot to be
empty, and CONST_SCRIPTCODE fixes the scriptCode of a successful check.
Under the signature-disclosure and unique-key premises, a competitor must
reuse all k published signatures in the same slots. Its canonical scriptSig
therefore has the same bytes. The bare standard template excludes thresholds.
[Key threshold proofs](../LeanMiniscript/Extraction/LegacyThresholdProofs.lean).

The key choice `or_d(pk(K₁),or_d(pk(K₂),…pk(Kₙ)))` has all four
claims on each target. A successful standard P2SH competitor consumes
an empty argument for every failed CHECKSIG (NULLFAIL), then one
signature with no arguments left over (CLEANSTACK). CONST_SCRIPTCODE,
disclosure and unique-key validity identify the signature and its position
in the duplicate-free key list. For any compiled P2SH fragment,
`p2sh_recovery_iff` reduces canonical scriptSig uniqueness to recovering
the argument vector from successful clean redeem-script execution.
[Key choice proofs](../LeanMiniscript/Extraction/LegacyKeyChoiceProofs.lean),
[canonical recovery](../LeanMiniscript/Extraction/LegacyCanonicalRecoveryProofs.lean).

Under STRICTENC and CONST_SCRIPTCODE, a successful competitor CHECKSIG
on the fixed BASE script identifies the environment's selected signature
for that key. NULLFAIL identifies an empty failed slot.
`competing_multisig_frame` recovers the matched sublist of keys and
their signature lookups for a successful CHECKMULTISIG match on the
parent scriptCode. These results apply to arguments of any competing
witness that satisfies the disclosure assumptions. The typed recovery proof
locates these slots by splitting each executed child at its stack suffix.
[Signature-slot recovery](../LeanMiniscript/Extraction/LegacySignatureRecoveryProofs.lean),
[multisig matches](../LeanMiniscript/Extraction/LegacyMultiObligationProofs.lean).

`p2sh_competing_evaluate` takes a successful framed competitor under
CLEANSTACK, CONST_SCRIPTCODE and the two enabled timelock flags to an
execution of the concrete compiler output with the original redeem bytes.
Its final main stack has one truthy item. At each balanced child boundary
`evaluate_append_success` recovers the intermediate main and alternate stacks.
`evaluate_conditional` identifies the selected body and its input after the
selector is consumed. The typed induction uses these executions to identify the
original argument prefix of each selected child.
[Competing BASE execution](../LeanMiniscript/Extraction/LegacyCompetingExecutionProofs.lean).

For guarded chains, `guarded_p2sh_unique` recovers every competing argument
and proves equality of the complete canonical scriptSigs. An `and_v` may nest
on either side, with `v:`, `n:`, or `j:` applied to B children. Leaves include
PK, PKH, the four hash locks, constants and both timelocks. A successful V
child consumes exactly its generated prefix. Its caller passes the remaining
competitor slots to the next child. Terminal VERIFY fusion preserves this
inversion for every balanced child, including a CHECKMULTISIGVERIFY terminal.
[Guarded P2SH recovery](../LeanMiniscript/Extraction/LegacyGuardedRecoveryProofs.lean).

For a multisig child at any syntactic position, including inside a threshold,
`signature_in_child_satisfaction` locates a competitor's matched signature
in that child's generated satisfaction. Distinct keys exclude sibling rows.
STRICTENC excludes selectors and SEC keys, and the spend's material premises
exclude preimages as signature sources. `competing_multi_input` splits the
actual stack into k signatures, a NULLDUMMY and the untouched suffix. It also
recovers k empty signatures on a false result under NULLFAIL. On a true
result, `Recovers.multisig` identifies every consumed byte in its original
order, even if the environment supplies more than k usable signatures.
[Child disclosure and multisig recovery](../LeanMiniscript/Extraction/LegacyChildMultisigProofs.lean).

`conjunction_p2sh_unique` proves full canonical scriptSig equality for
arbitrarily nested `and_v(X,Y)`, `and_b(X,a:Y)` and typed `and_b(X,s:Y)` with the guarded leaves
above and multisig leaves. The BOOLAND result forces both children to
succeed. The compiler brackets every alternate-stack access, so evaluating
`a:Y` with the transaction oracle restores X's operand above Y's result.
For every admitted `s:Y`, a successful concrete execution leaves X's
operand and the stack suffix below Y's result. Replaying Y on its single
argument produces the same result, so its recovery uses only competitor
material. This holds for false and true outputs and arbitrary oracles.
[Swap operand recovery](../LeanMiniscript/Extraction/LegacySwapRecoveryProofs.lean),
[Conjunction recovery](../LeanMiniscript/Extraction/LegacyBooleanRecoveryProofs.lean).

For a threshold at any depth, `checked_threshold_position` traces a disclosed
BASE signature to its key's position in the generator's threshold selection.
A usable canonical dissatisfaction can contain only selectors and public
keys. The matched signature therefore comes from that position's canonical
satisfaction. Given the competing child rows, their exact true count and a
checked slot for each signed true child, `threshold_row_agreement` recovers
the entire threshold witness. Deriving these premises from an arbitrary
execution is complete for thresholds mixing PK, PKH and multisig leaves.
[Threshold signature positions](../LeanMiniscript/Extraction/LegacyThresholdDisclosureProofs.lean).

`signature_threshold_p2sh_unique` recovers each competing child row from
its CHECKSIG or CHECKMULTISIG result. NULLFAIL identifies failed signature
slots and NULLDUMMY identifies the multisig dummy. On success the proof
locates a signature checked for that child's key. Each trailing child may
use either admitted W wrapper. `Recovers.threshold` composes such child
proofs at any threshold position. It reads each OP_ADD in its actual
operand order and derives the true count from the terminal OP_EQUAL.
An expressive compound child can take several false paths. Signature
exclusion identifies the generated dissatisfaction for that position.
[Competing threshold rows](../LeanMiniscript/Extraction/LegacyThresholdRowRecoveryProofs.lean).

For any admitted threshold, `p2sh_threshold_competing_execution` derives
the actual argument blocks in wire order and exactly k true child results
from the framed competitor's accepted verdict and standard flags. Its
trace records each W execution at the incoming partial sum with the two
operands in their actual order. The concrete typed induction covers compound
B, V, K and W fragments and proves that unit outputs are encoded Booleans.
The whole-profile recovery induction supplies each child's material
and malleability evidence to match these blocks to generator projections.
[Typed competing executions](../LeanMiniscript/Extraction/LegacyTypedCompetingProofs.lean).

`nested_threshold_p2sh_unique` proves canonical scriptSig equality when
thresholds nest to arbitrary depth over PK, PKH and multisig leaves. Each
true child has a checked signature. Its key forces the generator to select
that position. At a successful threshold the k true positions exhaust the
selection, which excludes signatures for every false position. At a false
subthreshold with no such signature, every child is false, so its argument
block agrees with the count-zero dissatisfaction. Both W wrappers preserve
these properties.
[Nested threshold recovery](../LeanMiniscript/Extraction/LegacyNestedThresholdRecoveryProofs.lean).

`compound_checksig_input` traces every permitted K expression through its
verified guards and the executed arms of `andor`. At the PK or PKH leaf it
recovers the key, the competing signature slot and the stack suffix.
`checked_andor_arm` uses a successful check for an arm's key to recover the
generator's choice. `compound_key_p2sh_unique` proves scriptSig equality for
these trees when conditions are PK, PKH or multisig and the verified guards
are nested conjunctions, including hash locks and timelocks.
[Compound key recovery](../LeanMiniscript/Extraction/LegacyCompoundKeyRecoveryProofs.lean).

A signature-free condition of the form `j:and_v(V,1)` spends its empty
false row with a single empty item. On its true row, V checks every hash
opening and timelock in sequence. Each hash contributes its bound opening
and each timelock contributes zero arguments. These two rows can select
the arm of a compound key or participate in a threshold alongside PK, PKH
and multisig children. `guarded_threshold_p2sh_unique` and
`guarded_compound_key_p2sh_unique` prove canonical scriptSig equality
for those families.
[Signature-free guard recovery](../LeanMiniscript/Extraction/LegacyUnsignedGuardRecoveryProofs.lean).

`mixed_nested_threshold_p2sh_unique` allows those unsigned conditions
under either W wrapper and at any depth permitted by the type and
malleability rules. For a true subthreshold, each true child contributes
either a checked signature or an unsigned satisfaction that the generator
must select. The final count fixes all other positions. An expressive false
subthreshold requires every child's satisfaction to be signed, so excluding
signatures for that subtree forces its count to zero.
[Nested threshold recovery](../LeanMiniscript/Extraction/LegacyNestedThresholdRecoveryProofs.lean).

For nested `or_c` and `or_d`, a checked signature identifies the chosen
arm. A left-key signature cannot come from the left child's canonical
dissatisfaction on the right path. For an unsigned satisfaction, the
malleability rule makes the competing candidate signed and the generator
selects the unsigned row. `short_circuit_p2sh_unique` combines these facts
with verified sequences, signature leaves and signature-free guard rows.
The same short circuits can act as conditions in compound keys and as
children of nested thresholds.
[Short-circuit recovery](../LeanMiniscript/Extraction/LegacyShortCircuitRecoveryProofs.lean).

`ObservesB.orB` recovers both executions under BOOLOR when their B
and W children identify the two rows. A canonical one-true choice excludes
a checked signature for the other child. An unsigned satisfaction there
would supply a competing unsigned candidate, which the usable selection
also excludes. `boolean_choice_p2sh_unique` gives scriptSig equality for
nested `or_b` and `or_d` over the short-circuit programs, with either
admitted W wrapper.
[Boolean choice recovery](../LeanMiniscript/Extraction/LegacyBooleanChoiceRecoveryProofs.lean).

For arbitrary B/W operands of BOOLAND and BOOLOR, successful arithmetic
decoding gives the same truth bit as `castToBool` on each stack element.
`ClassifiesB.andB` and `ClassifiesB.orB` split the actual argument blocks
in either W output order. An expressive false conjunction with no disclosed
signature for either child must use both dissatisfactions. The same recovery
interface covers numeric timelocks, hash openings and `n:` normalization.
[Numeric operand recovery](../LeanMiniscript/Extraction/LegacyNumericRecoveryProofs.lean).

For B-, V- and K-valued `andor`, `BranchEvidence.andor` recovers the
selected arm's competing row from the guard and arm evidence. A checked
arm key identifies the generated branch. Otherwise a guard signature or
an unsigned candidate resolves the choice. On an expressive false row
with signatures excluded, the true-guard route would require a signature
from the guard's satisfaction or the then arm's forced dissatisfaction.
This leaves the two generated dissatisfactions on the else route.
[Conditional row agreement](../LeanMiniscript/Extraction/LegacyAndorRecoveryProofs.lean).

For `andor`, `or_c` and `or_d`, the BASE segment proofs route a guard
result through the actual NOTIF, IFDUP, ELSE and ENDIF instructions. Both
arms of `andor` have exact operation counts. A skipped compiled child
preserves both stacks and its enclosing conditions and incurs one charge
per opcode, including each skipped CHECKMULTISIG. The selected child runs
with its parent's scriptCode and a true condition. `orD_pk_left_verdict`
uses this routing to prove a concrete framed spend with one signature for
`or_d(pk(K),Y)` for any admitted Y. The general routing rules take
execution evidence for the selected children. The legacy profile rejects
`or_i` at every position.
[BASE branch execution](../LeanMiniscript/Extraction/LegacyBranchExecutionProofs.lean).

Trees with `pk` leaves and internal nodes `and_b(X,a:Y)` or `or_b(X,a:Y)`
have both generated verdicts and the resource claim for bare and P2SH.
The proof runs the left child with the right witness still on the main
stack, saves its result on the altstack, then runs the right child. Each
node charges three operations beyond the two child costs. The compiler's
201-op bound covers the combined main- and altstack peak. The whole-profile
P2SH theorem also recovers the competing arguments for these trees.
[Boolean tree execution](../LeanMiniscript/Extraction/LegacyBooleanProofs.lean).

`keyBranchProgram_claims` covers both generated verdicts and resource
limits for mixed trees of PK and verified PK. An `and_v`, `andor`,
`or_c` or `or_d` may contain the other branch forms recursively, as may
`and_b(X,a:Y)` and `or_b(X,a:Y)`. The compiler's 201-op limit bounds
the peak of both stacks for every generated row in this grammar. The BASE
frame rules also accept child-specific opcode charges and stack peaks.
In a conditional, the selected child contributes its actual charge and the
skipped child contributes its static count. The legacy profile excludes
`or_i` in both targets.
[Generated branch proofs](../LeanMiniscript/Extraction/LegacyGeneratedBranchProofs.lean),
[BASE frames](../LeanMiniscript/Extraction/LegacyExecutionFrameProofs.lean).

These mixed programs also admit nested `thresh` nodes. The first child
returns a Boolean. Each remaining child can wrap another mixed B program
in `a:` or use `s:pk`. The threshold generator's exact-count trace fixes
the argument order and gives k true rows for satisfaction and zero for
dissatisfaction. The BASE proof decodes each partial sum, handles both W
stack orders, and executes the final byte comparison. Its composition
theorem accepts any B and W children with the specified generated row
and static-cost bounds. A general `s:` child additionally needs one
argument on each usable row.
[Generated threshold proofs](../LeanMiniscript/Extraction/LegacyGeneratedThresholdProofs.lean).

A generated `multi(k,keys)` child can run over an arbitrary parent stack
suffix and altstack inside active conditionals. `generated_multi_frame`
checks both usable rows against the enclosing scriptCode. With n keys it
charges 1+n operations and needs at most k+n+3 stack slots above the
protected stacks. A satisfied `v:multi` runs the fused CHECKMULTISIGVERIFY
with the same charge and consumes its output. The registered top-level
multisig verdicts use these frames.
[Generated multisig frames](../LeanMiniscript/Extraction/LegacyMultiObligationProofs.lean).

`signatureBranch_claims` covers both generated verdicts and resource
limits for nested `and_v`, `and_b`, `or_b`, `or_c`, `or_d`, `andor` and
`thresh` with PK and multisig leaves, including their VERIFY forms.
The W children can use `a:` or a swap with a one-argument proof for
both usable rows. `s:pk` supplies this proof for any key. Each branch carries the exact
number of public keys charged by active CHECKMULTISIG instructions.
The satisfaction and dissatisfaction estimates bound that number on
their respective paths. At the root, 201 operations allow at most
604 combined stack slots under the frame bound of 3 × ops + 1.
At a threshold the same selected child advances the OP_ADD total and
the compiler's count-indexed maximum key charge.
[Dynamic branch costs](../LeanMiniscript/Extraction/LegacyDynamicBranchProofs.lean).

The same branch induction accepts constants, PKH and the SHA256, HASH256,
RIPEMD160 and HASH160 locks. PKH keeps the revealed key above the
signature while checking its HASH160, then checks the signature against
the enclosing scriptCode. A selected hash opening passes the 32-byte
size check and the digest comparison in four charged operations, including
the fused VERIFY form. A hash lock's dissatisfaction is DONTUSE. These
leaves can occur inside the mixed branches and thresholds on either target.
[Atomic BASE frames](../LeanMiniscript/Extraction/LegacyAtomicFrameProofs.lean).

For `after` and `older`, the BASE frame preserves the encoded lock operand.
`NumericRows` records its arithmetic decode and truth value. An `and_v`,
`andor` or `or_d` can return that number to its parent. The `n:` wrapper
normalizes the result, and a B child with the `u` modifier supplies the
canonical Boolean required by the threshold rule. Given a successful
B frame, `v:` either charges one extra OP_VERIFY or replaces the last
EQUAL, NUMEQUAL, CHECKSIG or CHECKMULTISIG with its VERIFY form. The
replacement preserves the child's exact charge, including active multisig
keys, and the BASE signature-deletion input.
[Numeric B results](../LeanMiniscript/Extraction/LegacyNumericRowProofs.lean),
[VERIFY frame](../LeanMiniscript/Extraction/LegacyVerifyFrameProofs.lean).

The size-decreasing induction in `typed_claims` proves generated satisfaction,
dissatisfaction and resource limits for both targets across all checked
fragment families. It handles B, V, K and W children at their inferred
types. A compound K leaves its selected public key above the signature
consumed by `c:`. A W can return a non-unit number in either stack order
to BOOLAND or BOOLOR. The threshold typing rule supplies unit numbers
for OP_ADD.
[Typed BASE induction](../LeanMiniscript/Extraction/LegacyTypedRowProofs.lean),
[compound key frames](../LeanMiniscript/Extraction/LegacyKeyRowProofs.lean),
[numeric W frames](../LeanMiniscript/Extraction/LegacyNumericBooleanProofs.lean).

`Spend.Framed` bounds each item of the actual scriptSig at 520 bytes.
For P2SH its argument vector ends with the fixed redeem script.
`RowSelection` carries the item bound to the children that produced the
selected row, including the reversed sequence of witnesses consumed by
a threshold. At `j:`, the child's `n` modifier supplies a nonempty top
argument on satisfaction. Its size fits the Script number read by the
guard under every flag set admitted by `Run`. The empty dissatisfaction
skips the child and pays its static opcode charge.
[Row selection](../LeanMiniscript/Extraction/LegacyExecutionFrameProofs.lean),
[size guard](../LeanMiniscript/Extraction/LegacySizeGuardProofs.lean).

Across the checked legacy profile, every usable generated row consumes
zero arguments when its type has the `z` modifier and exactly one when
it has `o`. The result holds for both projections and every environment.
For a permitted `s:X`, the Bo typing rule supplies the single argument
needed to execute the child above the saved stack value.
[Generated argument counts](../LeanMiniscript/Extraction/LegacyGeneratedArityProofs.lean).

## Native generator model assumptions

For the transaction oracle, `concreteEnv_sound` constructs an environment
from a passing `materialOK` check. Its positive and negative material has
the stated meaning at every key and lock. Empty signatures fail at every
key. Outside the fragment the generator chooses between 32 zero bytes and
32 bytes of value one. The kernel checks that SHA256, HASH256, RIPEMD160
and HASH160 each distinguish those samples. Both generated rows, signature
encodings and the disclosure checks are preserved. This construction uses
the input, amount, signature version and scriptCode passed to the oracle.
[Concrete environment](../LeanMiniscript/Extraction/ConcreteGeneratorEnvironmentProofs.lean).

For a fixed native input, run `GeneratorEnvironment.materialOK` with the
transaction oracle, amount, signature version and scriptCode used by the
spend. It checks signature validity and encoding at the provider's selected
keys, plus 32-byte openings and negative examples at the fragment's hash
locks. `scoped_sound` supplies both `NativeSpend.sound` and
`NativeSpend.encoding` for `restrictEnv`. `scoped_candidates` preserves the
original generator's complete candidate pair and `scoped_disclosure` preserves
the slot and role checks used by `transaction_unique`.
[Environment construction](../LeanMiniscript/Extraction/GeneratorEnvironmentProofs.lean).

| Premise | Where an interpretation of the opaque symbols is used |
| --- | --- |
| `MaterialAgreement` | Signature validity on each selected key/signature pair and opening tests on each supplied or negative lock value. `of_agreesOn` accepts the existing finite material relation on `generatorItems`. |
| `EmptySignatures` | The abstract witness-v0 ECDSA checker rejects the empty signature for **every** key at the environment digest. The current `SatEnv.Sound` quantifies over all keys. Tapscript discharges this premise by its empty-signature rule. |
| `HashDefaults` | `of_transaction` transports the checked concrete samples into the abstract model given agreement on the eight listed `defaultCalls`. |
| `CompiledScriptBytes`, `NativeSpend.OnPath` | Concrete and abstract PKH hashes must agree on the compiled key inputs to transport concrete bytes. Signature and hash responses must agree on the reached calls of the witness whose verdict is transported. |
| `WitnessMaterial.AgreesOn` | Recovery uses signature, lock and key-hash comparisons on published and competing bytes. The signature-origin, unique-key, opening and role checks still concern this particular competitor. |

[Compiled transaction obligations](../LeanMiniscript/Extraction/CompiledOracleTraceProofs.lean),
[material checks](../LeanMiniscript/Extraction/WitnessMaterialProofs.lean).

With the transaction oracle selected as the relational model,
`NativeTransaction.compiledBytes` derives the PKH width and serialization
from the concrete compiler. `generatorMaterial` turns the finite transaction
check into `SatEnv.Sound` and encoding soundness for the restricted
environment, preserving both candidate rows. `ThirdPartyKnowledge.witness`
derives the witness contract from signature reuse and key binding, secrecy
for undisclosed lock openings, and second-preimage assumptions for disclosed
openings and key hashes. The hash-slot and P2WSH signature-role checks use
the same provider and oracle. These material and compilation theorems apply
before the compiled-spend execution and recovery inductions.
[Native transaction material](../LeanMiniscript/Extraction/NativeTransactionMaterialProofs.lean).

## Round 9

For native P2WSH and committed, annex-free Tapscript, `NativeTransaction.Spend.satisfaction`
proves that the generated final witness passes `verifyTransactionInput`.
`dissatisfaction` gives the exact EVAL_FALSE error for a generated
dissatisfaction, and `resources` rules out a resource-limit error for
either generated projection. `unique` recovers the original arguments
from a successful competing witness on the same input and suffix. It
takes the named third-party knowledge assumptions and the finite slot
and P2WSH signature-role checks. All four take the concrete compiled
bytes, transaction setup, flags, signing context and checked provider.
[Native spend theorems](../LeanMiniscript/Extraction/NativeTransactionSpendProofs.lean).

The existing execution, resource and recovery inductions quantify over the
hash and signature callbacks. The native theorems instantiate them with the
transaction oracle for the actual input, amount, version and scriptCode.
`family_eq_spec` identifies that oracle with the independent ECDSA, BIP340
and digest specifications. `eval_iff` and `runtimeEval_iff` relate their
execution judgments at a fixed scriptCode. CI checks the eight generic
obligation types and traverses the four native proof dependencies for use
of the default abstract primitives.
[Transaction primitive proofs](../LeanMiniscript/Extraction/TransactionOracleTrace.lean),
[dependency audit](../scripts/proof_axioms.lean).

The eight legacy obligations now admit positive FindAndDelete counts
when CONST_SCRIPTCODE is off. CHECKSIG uses the scriptCode after deleting
its signature push. CHECKMULTISIG uses the result of sequentially deleting
every push in the selected group. `JointSignatures` checks provider
signatures on those bytes for groups of up to 20 selected signatures.
This sufficient condition also covers combinations a particular fragment
may never select. Empty signatures fail on every resulting scriptCode,
including when OP_0 occurs at an opcode boundary. With CONST_SCRIPTCODE
on, the run enforces zero deletions and canonical key binding compares
both keys on the original bytes.
[Legacy run](../LeanMiniscript/Extraction/LegacySpendObligations.lean),
[multisig execution](../LeanMiniscript/Extraction/LegacyMultiObligationProofs.lean).

### Legacy size and sanity at rust-miniscript adf262b

Both `Legacy` and `BareCtx` read the satisfaction's `max_script_sig_size`.
The estimator assumes a 73-byte ECDSA signature push, including the push
opcode and sighash byte. The following counts compare argument bytes at
that allowance. For a P2SH descriptor the redeem-script push is additional.
[Fragment size API](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/mod.rs#L592-L607),
[per-fragment estimates](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/types/extra_props.rs#L201-L299),
[P2SH descriptor](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/descriptor/sh.rs#L179-L191).

| CHECKSIG on explicit PKH | Rust estimate | Lean `serializeArguments` with a 72-byte signature |
| --- | ---: | ---: |
| 33-byte compressed key | 107 | 107 |
| 65-byte uncompressed key | 138 | 139 |

For the uncompressed key the pinned PKH formula charges 65 bytes. The
actual key push needs 66. The Lean equalities quantify over byte arrays
of the given sizes. They establish the wire accounting without assuming
that a particular transaction admits a signature of that length. In the
Rust Legacy local-policy check the 1,650-byte cap applies to the estimated
fragment satisfaction. Lean's `StandardCanonical.scriptSigSize` checks
the actual serialized arguments and includes the redeem-script push for
P2SH. Estimates and actual scriptSig lengths therefore cannot be equated
across the profile.
[Wire-size theorems](../LeanMiniscript/Extraction/LegacyProfileComparisonProofs.lean),
[Legacy policy](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/context.rs#L436-L471).

| Check | Pinned upstream | Lean legacy entry point |
| --- | --- | --- |
| BASE language and limits | Context parameters admit compressed and uncompressed SEC keys, exclude d:, or_i and multi_a, and set limits of 201 operations and 520 P2SH or 10,000 bare script bytes. | `compile?` checks resolved SEC keys, B typing, constructor restrictions, the computed satisfaction op count and serialized script size. |
| Bare relay template | The top-level check admits PK, PKH and multisig with at most three keys, including raw PKH and sorted multisig forms. | `compileStandardBare?` exposes PK, explicit PKH and ordered multisig in this fragment representation. |
| Signatures and duplicate keys | `validate(Ctx::SANE)` requires nonmalleability, a signature on every satisfaction and no repeated keys. | `Run` requires the signed and nonmalleable modifiers and duplicate-free keys. The kernel proves that `compile?` alone accepts the sigless constant 1 in both targets. |
| Timelocks, depth and key derivation | SANE rejects an unspendable mixed-timelock path, trees deeper than 402 and inconsistent multipath key lengths. | The legacy compiler and run have no equivalent mixed-timelock or depth predicate. The fragment already contains resolved keys. Actual timelocks are checked at the input. |
| Availability | The pinned SANE parameter permits unsatisfiable scripts. The separate local consensus check rejects missing satisfaction data. | `compile?` requires a satisfaction op-count estimate. Provider availability is checked for the chosen transaction. |

These entry points share individual checks and give different answers for
some inputs. The comparison is with the pinned Rust source. The Lean
theorems cover the byte counts and compilation examples above.
[Validation parameters](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/validation.rs#L73-L155),
[validation logic](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/mod.rs#L350-L499),
[Legacy context](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/context.rs#L368-L472),
[bare context](https://github.com/rust-bitcoin/rust-miniscript/blob/adf262b349c2837d6e3368c3e057568710c442c8/src/miniscript/context.rs#L746-L847),
[Lean compiler domain](../LeanMiniscript/Miniscript/LegacyContextProofs.lean).

### OP_SHA1

`SHA1.Fips.compress_eq` relates the executable compressor to the
five-word feed-forward after 80 FIPS rounds. Its schedule proof relates
each array entry to the independent recurrence on earlier word indices.
`hash_eq` proves that hashing a byte array produces the big-endian digest
of the padded block sequence, and `digest_size` proves its width is 20
bytes. FIPS specifies messages shorter than 2⁶⁴ bits. The Lean padding
encodes the low 64 bits of the length. `evaluate_sha1_fips` gives the
active opcode's stack result for any nonempty input stack and continuation.
[SHA-1 proofs](../LeanMiniscript/Bitcoin/Sha1Proofs.lean),
[opcode theorem](../LeanMiniscript/Extraction/BitcoinCoreExecutionProofs.lean),
[FIPS 180-4, §§4–6.1](https://doi.org/10.6028/NIST.FIPS.180-4).

## Round 10

For a native Tapscript input, `Spend.satisfactionAtLeaf` proves that the
generated arguments, committed script, control block and optional annex
pass `verifyTransactionInput`. The annex is absent or starts with 0x50.
`Spend.uniqueAtLeafWithAnnex` recovers those arguments from an accepted
third-party witness on the same input with identical script bytes, leaf
version 0xc0 and the same annex. `Spend.uniqueAtLeaf` specializes this to
the annex-free case.

The provider, signature reuse and key binding checks use the leaf's signing
context with that annex. Recovery retains the sane fragment's signature,
non-malleability and distinct-key requirements and the round 9 disclosure
and slot premises. The verifier authenticates the competing control block
against the indexed output key. Its Merkle path and length can differ.
Each execution gets 50 plus the serialized size of its own witness,
including the control block, annex and CompactSize prefixes.
[Framing and budget checks](../LeanMiniscript/Extraction/TaprootCompetitorExamples.lean).

`competingScriptPath_iff` also covers different leaves and tagged annexes.
Acceptance requires a valid opening for that script and version. A 0xc0
leaf runs with the competitor's annex and witness budget. A future version
follows the upgrade flag. A key-path competitor needs its own successful
signature check. Adding an annex increases every successfully constructed
signing preimage by 32 bytes at fixed transaction, path and hash type.
An output can authorize several leaves, so a claim of whole-witness
uniqueness would also require restrictions on other authorized paths and
on alternative openings of the same leaf. Argument recovery across
different annexes remains outside this result.
[Competitor theorems](../LeanMiniscript/Extraction/TaprootCompetitorProofs.lean),
[BIP341](https://bips.dev/341/), [BIP342](https://bips.dev/342/),
[BIP379 third-party assumptions](https://bips.dev/379/#malleability).

## Sighash invariance across two transactions

[Sighash proofs](../LeanMiniscript/Bitcoin/SighashInvariance.lean) apply the
BIP143 and BIP341 field theorems to both transactions. In the Bitcoin
`Sighash` namespace, `witnessV0_invariant` gives a shared successful digest.
`keyPath_invariant` gives the same successful signing message and tagged
digest on both sides. These are sufficient conditions for the signing APIs.

Both transactions keep version, locktime and the signed input. Each input
index must exist and every outpoint txid must have 32 bytes. Witness v0
uses the same scriptCode and amount. Taproot uses key-path contexts with
the same annex (absent or starting with 0x50), a uint32 signing index and
one spent output per input even with ANYONECANPAY (ACP). The caller
establishes prevout provenance and supplies the correct signing context.

| Mode (hex) | Inputs and index | Outputs |
| --- | --- | --- |
| NONE (02) | Fixed index. Witness v0 keeps ordered outpoints. Taproot keeps all inputs and spent outputs. | Any |
| SINGLE (03) | Same as NONE | Same output at that index |
| ALL with ACP (81) | Signed input may move with its spent output. Other inputs may change. | Identical array |
| NONE with ACP (82) | Same as 81 | Any |
| SINGLE with ACP (83) | Same as 81 | Same output at the respective signing indices |

In mode 83, a permutation can move a signed input from index `i` to `j`
when its output moves from `i` to `j` too. The proofs also allow insertions
and deletions elsewhere. In either SINGLE mode, both lookups may miss for
witness v0, which uses a zero output component. Taproot requires a matching
output and returns `missingSingleOutput` if it is absent in a valid context.

For 03, `witnessV0_single_other_sequence` changes any one other input's
nSequence. The digest stays fixed. `keyPath_single_message` locates
`hashSequences` over all inputs in the Taproot message. The
[paired checks](../LeanMiniscript/Bitcoin/SighashInvarianceExamples.lean)
change the second sequence from 8 to 9 while signing input zero. They check
distinct Taproot digests for this pair. The proofs assume no hash injectivity
and make no claim about general digest inequality or transaction acceptance.

## Two-key policy witness observation

[twoKey_wire_iff](../LeanMiniscript/Policy/WitnessObservation.lean) covers
`or(p@pk(A),q@pk(B))` when `compilePolicy .p2wsh` returns a sane
`or_b(pk(A),s:pk(B))` and the concrete script serializes successfully.
The weights guide compilation. The theorem leaves the compiler shape as
a premise because other weights can produce a different script, such as
`or_d(pk(A),pkh(B))` for the [99-to-1 example](../LeanMiniscript/Policy/CompilerExamples.lean).

Both environments return X for A. Only the second returns Y for B, which
forces A and B to be distinct. These two lookups suffice even if other
environment fields differ. Both calls generate a final witness. Their
serialized bytes agree exactly when X costs at most as much as Y, counting
each signature's CompactSize length prefix. The left row wins ties. The
two-signature row is marked DONTUSE. A cheaper Y changes the witness from
`[empty, X, script]` to `[Y, empty, script]` and shortens it. With the
policy and X fixed, observing the former witness cannot distinguish an
absent B signature from an available one of equal or higher cost.

`twoKey_verified` proves that the shared witness passes `coreVerifyScript`
for the same native P2WSH spend under `CompiledScriptSpend` and
`CompiledScriptRun` for the original environment. This uses the modeled
flags, context, material soundness, encodings and oracle agreement.
Acceptance of the published witness says nothing about the unused Y.
[Signed examples](../LeanMiniscript/Policy/WitnessObservationExamples.lean)
check the equal-weight compiler result, default BIP143/ECDSA filtering
of X and both choices of Y, and transaction-backed verification for the
original, tied and cheaper cases. The observation excludes signing requests,
partial signatures and timing.

## PSBT witness observation

[WitnessObservation.finalizeInput_same_witness](../LeanMiniscript/Psbt/WitnessObservation.lean)
compares two calls to `Psbt.finalizeInput {}` on input zero of a one-input
v0 PSBT spending `wsh(multi(2,A,B,C))`. The input map contains a witness
UTXO and partial signatures X and Y for A and B. The second run adds Z
for C. The unsigned transaction, output maps, prevout, descriptor and
common signatures stay fixed.

`Checks` requires successful field decoding, distinct keys, a sane fragment,
a matching compiled output, and default BIP143/ECDSA acceptance of all
three signatures. The explicit stack `[empty, X, Y, witnessScript]` must fit
CompactSize bounds and pass the modeled script verifier. If Z costs at
least as much as each of X and Y, both runs succeed and publish the same
PSBT with that stack. An observer of the final witness alone cannot tell
these runs apart. The input maps and the work spent verifying signatures
can differ. Prevout provenance remains the caller's responsibility.

The exact-count selector processes descriptor keys in order. Each signature
costs its bytes including the sighash byte plus its CompactSize length
prefix. Ties keep the earlier pair. The dummy and script are common.
[Fixed examples](../LeanMiniscript/Psbt/WitnessObservationExamples.lean)
check lengths 71, 72, 72 and 71, 72, 71. In the second case adding Z
changes the published pair from X,Y to X,Z. These outputs distinguish
the two inputs when the observer knows the possible signature sets and
selection rule. The witness alone does not reveal every available signature.

## Independent UTXO updates

[Utxo.step_commute](../LeanMiniscript/Extraction/UtxoOrder.lean) proves that
both orders succeed with the same lookup function on every outpoint.
Each transaction starts from the same view with distinct, present inputs
and fresh outputs. Both vectors are nonempty with uint32 indices. Input
outpoints have 32-byte hashes and exclude the null outpoint. Output keys
use the transaction's computed wire-order txid and output index. The two
sets of consumed and created keys must be disjoint across transactions.
This excludes shared spends, parent-child dependencies and colliding
outputs without assuming hash injectivity.

For either transaction, `prevouts_preserved` gives one array in input
order before and after the other update. With flags, index and witness
fixed, `verify_preserved` gives the same `verifyTransactionInput` result
and `verify_ok_after` propagates success.
[Examples](../LeanMiniscript/Extraction/UtxoOrderExamples.lean) check both
orders, a double spend and a child spending its parent's second output.

The initial view supplies prevout provenance. The step records every
output and checks availability separately from scripts. It does not
establish amounts in range, value conservation, maturity, finality,
block limits or consensus acceptance.

## Transaction input verdicts and prevout sources

For Core-admissible flags,
[VerifyBoundary.transaction_decides](../LeanMiniscript/Extraction/TransactionBoundaryProofs.lean)
characterizes every result of `verifyTransactionInput`. The Lean API checks
the input index, spent output count and all outpoint hash widths in that
order. Once setup succeeds, the independent byte and witness rules select
the first error or success for BASE, native and wrapped witness v0, and
both native Taproot paths. Script requests use the transaction primitive
specifications. The key-path rule distinguishes signature size, hash type
or message failure, and signature failure.
[transaction_supported](../LeanMiniscript/Extraction/VerificationErrorProofs.lean)
excludes the model-only `unsupported` error for all flags.

Given a successful `Utxo.run`,
[run_lookup and run_resolves](../LeanMiniscript/Extraction/UtxoProvenance.lean)
identify each prevout with an initial coin or a specific output of an
earlier request. No intervening request touches its key.
[run_setup and run_verdict](../LeanMiniscript/Extraction/UtxoVerificationProofs.lean)
derive context construction and a script verdict for every recorded input.
For admissible flags, `run_decides` recovers the exact result from the
initial view, request prefix and current request. The prefix can contain
script failures because the traversal records those failures and continues.

## Consecutive UTXO traversals and input acceptance

[source_append_iff](../LeanMiniscript/Extraction/UtxoHistory.lean) replaces
the view produced by a successful traversal with its initial view and
request history. The equivalence holds for any later prefix. When the
second traversal succeeds, `run_resolves_from` identifies every input of
every request in that traversal with its source in the combined history.

[run_all_ok_iff](../LeanMiniscript/Extraction/UtxoAcceptance.lean) characterizes
the existence of a trace with a given final view and only successful
results. The updates must produce that view, each transaction must be
`Ready` in its pre-step view, and every input must pass `verifyAt` there.
For example, two inputs spending the same coin can pass their individual
script checks while the duplicate prevents a trace.

Given both traversals, `run_request_ok_iff_core` equates success of all
inputs at one position with Lean's `coreVerifyScript` accepting them on
one ordered prevout vector from the combined history. For Core-admissible
flags in the second traversal, `run_all_decide_iff` gives the independent
script judgment for every input there. Neither theorem requires earlier
scripts to pass. The [examples](../LeanMiniscript/Extraction/UtxoOrderExamples.lean)
include a failed parent whose output is spent in a later traversal. These
claims cover the model's UTXO checks and input scripts. Full transaction
consensus validation remains outside this model.

## Next proof steps

The Lean judgment still uses GetOp, raw Script execution and control-block
verification. The pinned C++ comparison tests the translation on concrete
inputs. A proof of the C++ implementation itself remains open. Provenance
starts at the initial view, and callers of the direct input API still supply
the spent vector. The cryptographic disclosure and binding assumptions
describe the permitted competing witnesses at a compiled leaf.

**Outside per-input VerifyScript (rank 10).** Transaction and block sigop
cost aggregates scriptPubKey, redeem-script and witness-program counts
across inputs. These global limits belong to a separate verification layer.
