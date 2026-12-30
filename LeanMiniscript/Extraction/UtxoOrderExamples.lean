import LeanMiniscript.Extraction.UtxoDependencyOrder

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

-- Mix the parent's second output with an untouched initial coin. A
-- different script on each prevout makes a reversed lookup observable.
private def mixed : Transaction :=
  ⟨2, #[input (outputKey a 1), input (old 3)], #[coin 97], 0⟩

private def mixedView : View := fun k =>
  if k.txid = (old 3).txid ∧ k.index = 3 then some ⟨50, ⟨#[0x00]⟩⟩ else initial k

-- Both spends are possible initially. Either one rules out the other.
private def rival : Transaction := ⟨2, #[input (old 0)], #[coin 19], 0⟩

#guard ¬ Independent a rival
#guard (step initial rival).isSome
#guard ((step initial a).bind (step · rival)).isNone
#guard ((step initial rival).bind (step · a)).isNone

private def plain (tx : Transaction) : Request := ⟨tx, {}, fun _ => []⟩

#guard match run mixedView [plain a, plain mixed] with
  | some (_, [_, o]) =>
    decide (o.spent.map TxOutput.amount = #[49, 50] ∧
      o.results = #[.ok (), .error (.verification (.script .evalFalse))])
  | _ => false
#guard (run mixedView [plain mixed, plain a]).isNone

-- The direct API checks the index, vector length and all outpoint widths
-- before executing the selected input. The checked traversal rejects this
-- malformed second outpoint before recording either verdict.
private def malformed : Transaction :=
  { a with inputs := #[input (old 2), input ⟨ByteArray.empty, 0⟩] }

#guard verifyTransactionInput {} malformed #[] 2 [] == .error (.context .inputIndex)
#guard verifyTransactionInput {} malformed #[] 0 [] == .error (.context .spentOutputCount)
#guard verifyTransactionInput {} malformed #[coin 40, coin 20] 0 [] == .error (.context .outpointHashSize)
#guard (run (fun k => if k.txid.size = 0 then some (coin 20) else initial k) [plain malformed]).isNone

-- Only the second input has an unexpected witness. This error stays with
-- the parent while its output is available to the child.
private def withWitness : Request :=
  ⟨a, { p2sh := true, witness := true }, fun i => if i.val = 0 then [] else [ByteArray.empty]⟩

-- Three sources in input order: the first traversal, the initial view,
-- and the second traversal. The final input still runs after EVAL_FALSE.
private def joined : Transaction :=
  ⟨2, #[input (outputKey a 1), input (old 3), input (outputKey b 0)], #[coin 127], 0⟩

private def checkContinuation (u : View) (parent : Request)
    (firstOK secondOK : Bool) : Bool := Id.run do
  let some (mid, [p]) := run u [parent] | return false
  let some (final, [q, c]) := run mid [plain b, plain joined] | return false
  let some (_, whole) := run u [parent, plain b, plain joined] | return false
  let allOK := fun (entries : List Observation) =>
    entries.all fun o => o.results.all fun v => decide (v = .ok ())
  let middle : Except TransactionVerificationError Unit :=
    if secondOK then .ok () else .error (.verification (.script .evalFalse))
  return allOK [p] == firstOK && allOK [q, c] == secondOK &&
    allOK whole == (firstOK && secondOK) &&
    decide (whole.map Observation.results = [p.results, q.results, c.results] ∧
      c.spent.map TxOutput.amount = #[49, 50, 29] ∧ c.results = #[.ok (), middle, .ok ()]) &&
    (final (outputKey joined 0)).isSome

#guard checkContinuation initial (plain a) true true
#guard checkContinuation initial withWitness false true
#guard checkContinuation mixedView (plain a) true false
#guard checkContinuation mixedView withWitness false false

-- Each lookup succeeds in isolation, but repeating a key fails Ready.
private def duplicate : Transaction := { a with inputs := #[input (old 2), input (old 2)] }

#guard accepted initial duplicate ⟨0, by decide⟩ && accepted initial duplicate ⟨1, by decide⟩
#guard (run initial [plain duplicate]).isNone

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

-- Insert b between the parent and child without supplying any swap positions.
private def checkInterleaved (parent : Request) (second : Except TransactionVerificationError Unit) :
    Bool := Id.run do
  let some moved := checkDependencyOrder (family parent) [0, 2, 1] | return false
  let some (_, [p, t, c]) := run initial moved | return false
  return decide (p.spent.map TxOutput.amount = #[40, 20] ∧ p.results = #[.ok (), second] ∧
    t.spent.map TxOutput.amount = #[30] ∧ t.results = #[.ok ()] ∧
    c.spent.map TxOutput.amount = #[49] ∧ c.results = #[.ok ()])

#guard checkInterleaved (plain a) (.ok ())
#guard checkInterleaved withWitness (.error (.verification .witnessUnexpected))
#guard (checkDependencyOrder (family withWitness) [2, 0, 1]).isSome
#guard (checkDependencyOrder (family withWitness) [1, 2, 0]).isNone
#guard (checkDependencyOrder [plain a, plain rival] [1, 0]).isNone
-- Preserving a shared spend's order does not make the source traversal succeed.
#guard (checkDependencyOrder [plain a, plain rival] [0, 1]).isSome
-- The same transaction can occur with different witnesses. Check both positions.
#guard match checkDependencyOrder [plain a, withWitness] [0, 1] with
  | some [p, q] => (List.ofFn p.witness).map List.length == [0, 0] &&
      (List.ofFn q.witness).map List.length == [0, 1]
  | _ => false
#guard (checkDependencyOrder [plain a, withWitness] [0, 0]).isNone
#guard (checkDependencyOrder [] []).isSome
#guard (checkDependencyOrder (family withWitness) [0, 0, 2]).isNone
#guard (checkDependencyOrder (family withWitness) [0, 1]).isNone
#guard (checkDependencyOrder (family withWitness) [0, 1, 3]).isNone

end LeanMiniscript.Extraction.Utxo.Examples
