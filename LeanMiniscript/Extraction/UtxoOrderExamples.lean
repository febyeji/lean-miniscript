import LeanMiniscript.Extraction.UtxoTrace

namespace LeanMiniscript.Extraction.Utxo.Examples

open LeanMiniscript.Bitcoin

private def old (n : UInt32) : OutPoint := ⟨⟨Array.replicate 32 0x11⟩, n⟩
private def input (k : OutPoint) : TxInput := { previousOutput := k, sequence := 0xffffffff }
private def coin (n : UInt64) : TxOutput := ⟨n, ⟨#[0x51]⟩⟩

private def initial : View := fun k =>
  if k.txid = (old 0).txid then
    #[coin 20, coin 30, coin 40, coin 50][k.index.toNat]?
  else none

-- Different amounts and nonascending indices make the input order observable.
private def a : Transaction :=
  ⟨2, #[input (old 2), input (old 0)], #[coin 10, coin 49], 0⟩
private def b : Transaction :=
  ⟨2, #[input (old 1)], #[coin 29], 0⟩

private def amounts (u : View) (tx : Transaction) :=
  (prevouts u tx).map (·.map TxOutput.amount)

private def checkOrder (first second : Transaction) : Bool := Id.run do
  let some mid := step initial first | return false
  let some final := step mid second | return false
  return amounts mid second == amounts initial second &&
    [old 0, old 1, old 2, old 3, outputKey a 0, outputKey a 1, outputKey b 0].map
      (fun k => (final k).map TxOutput.amount) ==
      [none, none, none, some 50, some 10, some 49, some 29]

#guard Independent a b
#guard amounts initial a == some #[40, 20]
#guard checkOrder a b && checkOrder b a

private def accepted (u : View) (tx : Transaction) (i : Fin tx.inputs.size) : Bool :=
  match verifyAt u tx {} i [] with
  | some (.ok ()) => true
  | _ => false

#guard accepted initial a ⟨0, by decide⟩ && accepted initial a ⟨1, by decide⟩
#guard accepted initial b ⟨0, by decide⟩
#guard accepted (update initial b) a ⟨0, by decide⟩ && accepted (update initial b) a ⟨1, by decide⟩
#guard accepted (update initial a) b ⟨0, by decide⟩

-- Repeated inputs and occupied output keys fail the checked step.
#guard (step initial { a with inputs := #[input (old 2), input (old 2)] }).isNone
#guard (step (fun k => if k.txid = a.txid then some (coin 7) else initial k) a).isNone

-- A child can spend the second output only once the parent has run.
private def child : Transaction := ⟨2, #[input (outputKey a 1)], #[coin 48], 0⟩

#guard ¬ Independent a child
#guard (step initial child).isNone
#guard ((step initial a).bind (step · child)).isSome

-- Both spends are possible initially. Either one rules out the other.
private def rival : Transaction := ⟨2, #[input (old 0)], #[coin 19], 0⟩

#guard ¬ Independent a rival
#guard (step initial rival).isSome
#guard ((step initial a).bind (step · rival)).isNone
#guard ((step initial rival).bind (step · a)).isNone

private def plain (tx : Transaction) : Request := ⟨tx, {}, fun _ => []⟩

-- Only the second input has an unexpected witness. This error stays with
-- the parent while its output is available to the child.
private def withWitness : Request :=
  ⟨a, { p2sh := true, witness := true }, fun i => if i.val = 0 then [] else [ByteArray.empty]⟩

private def family (parent : Request) := [parent, plain child, plain b]

private def checkTrace (parent : Request) (second : Except TransactionVerificationError Unit) :
    Bool := Id.run do
  let some (u, [p, c, t]) := run initial (family parent) | return false
  let some moved := reorder Request.tx [1, 0] (family parent) | return false
  let some (v, [t', p', c']) := run initial moved | return false
  let summary := fun o : Observation => (o.spent.map TxOutput.amount, o.results)
  let balances := fun view : View =>
    [old 0, old 1, old 2, old 3, outputKey a 0, outputKey a 1, outputKey b 0, outputKey child 0].map
      (fun k => (view k).map TxOutput.amount)
  return decide ([p, c, t].map summary =
      [(#[40, 20], #[.ok (), second]), (#[49], #[.ok ()]), (#[30], #[.ok ()])]) &&
    decide ([t', p', c'].map summary = [t, p, c].map summary) &&
    balances u == [none, none, none, some 50, some 10, none, some 29, some 48] &&
    balances v == balances u

#guard checkTrace (plain a) (.ok ())
#guard checkTrace withWitness (.error (.verification .witnessUnexpected))
#guard (reorder Request.tx [1, 0, 1] (family (plain a))).isNone
#guard (reorder Request.tx [0] [plain a, plain rival]).isNone
#guard (reorder Request.tx [2] (family (plain a))).isNone

end LeanMiniscript.Extraction.Utxo.Examples
