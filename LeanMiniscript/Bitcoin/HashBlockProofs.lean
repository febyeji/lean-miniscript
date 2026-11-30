import LeanHash160.SHA256
import Init.Internal.Order.While
import Lean

namespace LeanMiniscript.Bitcoin.HashBlocks
open LeanHash160

-- The pinned implementation keeps its intermediate registers private.
-- These scoped macros resolve its existing declarations for kernel proofs.
open Lean in
scoped macro "hashImpl%" algo:ident id:ident : term => do
  let root := `LeanHash160 ++ algo.getId
  return mkIdent (mkPrivateNameCore root (root ++ id.getId))

open Lean in
scoped macro "unfoldHashImpl " algo:ident id:ident : tactic => do
  let root := `LeanHash160 ++ algo.getId
  let decl := mkIdent (mkPrivateNameCore root (root ++ id.getId))
  `(tactic| unfold $decl:ident)

def padZeros (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | n + 1 => padZeros (bytes.push 0) n

abbrev padStep (_ : Unit) (b : ByteArray) : Id (ForInStep ByteArray) :=
  if b.size % 64 != 56 then pure (.yield (b.push 0)) else pure (.done b)

private theorem padSteps (b : ByteArray) (n : Nat)
    (endsAt : (b.size + n) % 64 = 56) (bound : n < 64) :
    forIn (m := Id) ({} : Lean.Loop) b padStep = padZeros b n := by
  change Lean.Loop.forIn _ _ _ = _
  induction n generalizing b with
  | zero =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Nat.add_zero] at endsAt
    simp [padStep, endsAt, padZeros, pure, bind]
  | succ n ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have more : b.size % 64 ≠ 56 := by omega
    simp [padStep, more, pure, bind, padZeros]
    exact ih (b.push 0) (by rw [ByteArray.size_push]; omega) (by omega)

theorem padLoop (b : ByteArray) :
    forIn (m := Id) ({} : Lean.Loop) b padStep =
      padZeros b ((120 - b.size % 64) % 64) :=
  padSteps b _ (by omega) (by omega)

/-- The 0x80 marker, zeros and low 64 bits of the original bit length.
SHA256 writes the length big-endian and RIPEMD160 writes it little-endian. -/
def padding (order : Internal.Endianness) (bytes : ByteArray) : ByteArray :=
  let n := (119 - bytes.size % 64) % 64
  let bitLength := UInt64.ofNat (bytes.size * 8)
  (List.range 8).foldl (fun acc i =>
    let j := match order with | .big => 7 - i | .little => i
    acc.push (((bitLength >>> UInt64.ofNat (8 * j)) &&& 0xff).toUInt8))
    (padZeros (bytes.push 0x80) n)

private theorem zeros_size (b : ByteArray) (n : Nat) : (padZeros b n).size = b.size+n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [padZeros, ih, ByteArray.size_push]; omega

theorem padding_eq (order : Internal.Endianness) (bytes : ByteArray) :
    Internal.padMessage order bytes = padding order bytes := by
  simp only [Internal.padMessage, padLoop, padding, UInt64.ofNat_mul]
  have count : (120 - (bytes.push 0x80).size % 64) % 64 = (119-bytes.size%64)%64 := by
    rw [ByteArray.size_push]; omega
  rw [count]
  generalize padZeros (bytes.push _) _ = b
  unfoldHashImpl Internal appendBitLength
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  cases order <;> rfl

theorem padding_blocks (order : Internal.Endianness) (b : ByteArray) :
    (padding order b).size = 64 * ((b.size+8)/64+1) := by
  have counted (f : Nat → UInt8) (ns : List Nat) (acc : ByteArray) :
      (ns.foldl (fun a i => a.push (f i)) acc).size = acc.size + ns.length := by
    induction ns generalizing acc with
    | nil => rfl
    | cons i ns ih => simp only [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega
  simp only [padding, counted, List.length_range, zeros_size, ByteArray.size_push]
  omega

theorem foldMap {α β : Type} (f : α → β) (g : β → Nat → β) (h : α → Nat → α)
    (step : ∀ a i, g (f a) i = f (h a i)) (ns : List Nat) (a : α) :
    ns.foldl g (f a) = f (ns.foldl h a) := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih => simp only [List.foldl_cons, step, ih]

/-- The first n slots have their specified values in a fixed-width word buffer. -/
def ArrayPrefix (width : Nat) (atWord : Nat → UInt32) (w : Array UInt32) (n : Nat) : Prop :=
  w.size = width ∧ ∀ j, j < n → w[j]! = atWord j

theorem fillPrefix {width : Nat} (atWord : Nat → UInt32) (f : Array UInt32 → Nat → UInt32)
    (start count : Nat) (w : Array UInt32) (hw : ArrayPrefix width atWord w start) (endBound : start+count ≤ width)
    (step : ∀ i a, start ≤ i → i < start+count → ArrayPrefix width atWord a i → f a i = atWord i) :
    ArrayPrefix width atWord ((List.range' start count).foldl (fun a i => a.set! i (f a i)) w) (start+count) := by
  induction count generalizing start w with
  | zero => exact hw
  | succ n ih =>
    have hs : start < w.size := by rw [hw.1]; omega
    have next : ArrayPrefix width atWord (w.set! start (f w start)) (start+1) := by
      refine ⟨(Array.size_set! ..).trans hw.1, ?_⟩
      intro j hj
      by_cases eq : start = j
      · subst j; rw [Array.getElem!_set!_self _ _ _ hs]; exact step _ _ (by omega) (by omega) hw
      · rw [Array.getElem!_set!_ne _ _ _ _ eq]; apply hw.2; omega
    rw [List.range'_succ, List.foldl_cons, show start+(n+1) = (start+1)+n by omega]
    exact ih (start+1) _ next (by omega) (fun i a lo hi ha => step i a (by omega) (by omega) ha)

end LeanMiniscript.Bitcoin.HashBlocks
