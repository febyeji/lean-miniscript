import LeanMiniscript.Psbt.WitnessObservation
import LeanMiniscript.TestSupport.Hex

namespace LeanMiniscript.Psbt.WitnessObservation.Examples

open LeanMiniscript.Bitcoin LeanMiniscript.TestSupport

-- Synthetic SIGHASH_ALL spend of 50,000 sats with public test keys G, 2G, 3G.
private def tied : Spend where
  global := [⟨recordKey KeyType.globalUnsignedTx,
    hex ("020000000111111111111111111111111111111111111111111111111111111111111111" ++
    "110000000000ffffffff0168bf000000000000015100000000")⟩]
  outputs := [[]]
  utxo := hex "50c300000000000022002012c2ffbc6ec1cf5d746dfbd49b1063356212ea55f43023ffc0145934af20c572"
  a := ⟨hex "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"⟩
  b := ⟨hex "02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5"⟩
  c := ⟨hex "02f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9"⟩
  x := hex ("3044022079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798" ++
    "0220401445d609d48cab14885d61ad64457221ae895a2eb4574604e0573352f82c0a01")
  y := hex ("3045022100c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709e" ++
    "e5022056d090c036169a137046c22b7ad0e5f0ceae085ba1e64c5dbeaf69e755c5982301")
  z := hex ("3045022100c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709e" ++
    "e5022073ce50f6151fdb5cd82421f42ff0a783fdc9afa93312fe27c8c294510fa8695101")
  script := hex ("52210279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f8179821" ++
    "02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee52102" ++
    "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f953ae")

private def cheaper : Spend :=
  { tied with z := hex ("3044022079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798" ++
    "0220339112d3fd8e0403bfc9228d4a725b816c37a629db0808bcf8f2fb5cb0b219f901") }

/-- Read the actual finalized field back through the PSBT decoder. -/
private def observe (s : Spend) (extra : Bool) : Option (List ByteArray) := do
  let result ← ((s.pending extra).finalizeInput {} 0 s.descriptor).toOption
  let decoded ← result.decode.toOption
  (← decoded.inputs[0]?).finalScriptWitness

-- Check the third signature even when the selector drops it.
private def accepted (s : Spend) : Bool :=
  match (s.pending true).decode with
  | .error _ => false
  | .ok decoded =>
    match decoded.unsignedTransaction with
    | .error _ => false
    | .ok tx => witnessV0Accept {} tx 0 s.script 50000 s.c.bytes s.z

example : [tied.x.size, tied.y.size, tied.z.size, cheaper.z.size] = [71, 72, 72, 71] ∧
    accepted tied = true ∧ accepted cheaper = true := by native_decide

-- With lengths 71, 72, 72 the earlier pair wins the tie.
example : observe tied false = some tied.witness ∧
    observe tied true = some tied.witness := by native_decide

-- A 71-byte third signature displaces the second signature.
example : observe cheaper false = some cheaper.witness ∧
    observe cheaper true = some [ByteArray.empty, cheaper.x, cheaper.z, cheaper.script] ∧
    observe cheaper false ≠ observe cheaper true := by native_decide

end LeanMiniscript.Psbt.WitnessObservation.Examples
