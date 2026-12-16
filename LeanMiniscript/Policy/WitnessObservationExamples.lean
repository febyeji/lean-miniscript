import LeanMiniscript.Policy.WitnessObservation
import LeanMiniscript.Psbt.Finalizer
import LeanMiniscript.TestSupport.Hex

namespace LeanMiniscript.Policy.WitnessObservation.Examples

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script
open LeanMiniscript.Psbt LeanMiniscript.TestSupport

-- Synthetic SIGHASH_ALL spend with public test keys G and 2G.
private def tx : Transaction :=
  ⟨2, #[{ previousOutput := ⟨⟨Array.replicate 32 0x11⟩, 0⟩, sequence := 0xffffffff }],
    #[⟨49000, hex "51"⟩], 0⟩

private def a : PubKey := ⟨hex "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"⟩
private def b : PubKey := ⟨hex "02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5"⟩
private def policy : Policy := .or' (.key a) (.key b)
private def script : ByteArray :=
  hex "21" ++ a.bytes ++ hex "ac7c21" ++ b.bytes ++ hex "ac9b"

private def x := hex ("3045022100c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709e" ++
  "e502205d39215645d1e450eaee37f172caa3205dd81627887e9ce484eafd3fbca71b1f01")
private def tie := hex ("3045022100c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709e" ++
  "e502207a36e18c24db259a52cb97ba27ea64b38cf3bd7519ab4eae8efe27a97689ec4d01")
private def cheaper := hex ("3044022079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798" ++
  "022073060abd26283149a51f14da21b852f3a7bf1c026cf87b7dbe355d0a28679b4e01")

private def env (extra : Option ByteArray) : SatEnv :=
  witnessV0Env {} tx 0
    { partialSigs := [(a.bytes, x)] ++ extra.toList.map (fun y => (b.bytes, y)) }
    script 50000

private def accepted (extra : Option ByteArray) : Bool :=
  match witness policy (env extra) with
  | none => false
  | some w =>
    match verifyWitnessV0Final {} tx 0 { scriptPubKey := ScriptBytes.p2wsh script }
        { witness := w } 50000 with
    | .ok () => true
    | .error _ => false

example : (match compilePolicy .p2wsh policy with
    | .ok sane => match sane.checked.fragment with
      | .or_b (.c (.pk_k l)) (.s (.c (.pk_k r))) => l == a && r == b
      | _ => false
    | .error _ => false) = true := by native_decide

-- Check that the BIP143/ECDSA filter actually supplies both competing signatures.
example : [x.size, tie.size, cheaper.size] = [72, 72, 71] ∧
    (env none).signatureFor a = some x ∧ (env none).signatureFor b = none ∧
    (env (some tie)).signatureFor a = some x ∧ (env (some tie)).signatureFor b = some tie ∧
    (env (some cheaper)).signatureFor a = some x ∧
    (env (some cheaper)).signatureFor b = some cheaper := by native_decide

example : witness policy (env none) = some [falseElement, x, script] ∧
    witness policy (env (some tie)) = some [falseElement, x, script] ∧
    witness policy (env (some cheaper)) = some [cheaper, falseElement, script] ∧
    (witness policy (env none)).map serializeWitness ≠
      (witness policy (env (some cheaper))).map serializeWitness ∧
    [none, some tie, some cheaper].all accepted = true := by native_decide

end LeanMiniscript.Policy.WitnessObservation.Examples
