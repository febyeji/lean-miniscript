import LeanMiniscript.Bitcoin.HashBlockProofs
import LeanMiniscript.Bitcoin.SHA1

namespace LeanMiniscript.Bitcoin.SHA1.Fips
open LeanHash160 HashBlocks

/-- FIPS 180-4 §§5.3.1 and 6.1.2, in register order a through e. -/
structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

def initial : Words := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

private def rotl (x : UInt32) (n : Nat) : UInt32 :=
  (x <<< UInt32.ofNat n) ||| (x >>> UInt32.ofNat (32 - n))

private def load (bytes : ByteArray) (offset : Nat) : UInt32 :=
  (List.range 4).foldl (fun w j => (w <<< 8) ||| (bytes.get! (offset + j)).toUInt32) 0

/-- The first sixteen words are the block in big-endian order. Later
words rotate the XOR of the four specified preceding words. -/
def wordAt (bytes : ByteArray) (off i : Nat) : UInt32 :=
  if i < 16 then load bytes (off + 4 * i)
  else rotl (wordAt bytes off (i-3) ^^^ wordAt bytes off (i-8) ^^^
    wordAt bytes off (i-14) ^^^ wordAt bytes off (i-16)) 1
termination_by i

private def extend (w : Array UInt32) (i : Nat) : UInt32 :=
  rotl (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1

private def schedule (bytes : ByteArray) (off : Nat) : Array UInt32 :=
  let first := (List.range' 0 16).foldl (fun w i => w.set! i (load bytes (off+4*i))) (Array.replicate 80 0)
  (List.range' 16 64).foldl (fun w i => w.set! i (extend w i)) first

theorem schedule_word (bytes : ByteArray) (off i : Nat) (bound : i < 80) :
    (schedule bytes off)[i]! = wordAt bytes off i := by
  let word := wordAt bytes off
  have init : ArrayPrefix 80 word (Array.replicate 80 0) 0 := ⟨rfl, by omega⟩
  have first := fillPrefix word (fun _ j => load bytes (off+4*j)) 0 16 _ init (by decide)
    (fun j _ _ hj _ => by simp [word, wordAt, hj])
  have full := fillPrefix word extend 16 64 _ first (by decide) (by
    intro j w lo _ pre
    unfold word
    rw [wordAt, if_neg (by omega)]
    simp only [extend, pre.2 (j-3) (by omega), pre.2 (j-8) (by omega),
      pre.2 (j-14) (by omega), pre.2 (j-16) (by omega), word])
  exact full.2 _ bound

/-- Section 4.1.1 permits OR in the choose and majority formulas. -/
private def phase (b c d : UInt32) (i : Nat) : UInt32 :=
  if i < 20 then (b &&& c) ||| ((~~~b) &&& d)
  else if i < 40 then b ^^^ c ^^^ d
  else if i < 60 then (b &&& c) ||| (b &&& d) ||| (c &&& d)
  else b ^^^ c ^^^ d

private def constant (i : Nat) : UInt32 :=
  if i < 20 then 0x5a827999 else if i < 40 then 0x6ed9eba1
  else if i < 60 then 0x8f1bbcdc else 0xca62c1d6

def round (s : Words) (i : Nat) (word : UInt32) : Words :=
  ⟨rotl s.a 5 + phase s.b s.c s.d i + s.e + constant i + word, s.a, rotl s.b 30, s.c, s.d⟩

def compress (s : Words) (bytes : ByteArray) (off : Nat) : Words :=
  let t := (List.range' 0 80).foldl (fun t i => round t i (wordAt bytes off i)) s
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e⟩

private def writeWord (acc : ByteArray) (w : UInt32) : ByteArray :=
  (List.range 4).foldl (fun b i => b.push (((w >>> UInt32.ofNat (8*(3-i))) &&& 255).toUInt8)) acc

/-- FIPS 180-4 §§5.1.1, 5.2.1 and 6.1.2 for byte-aligned messages.
The padding encodes the low 64 bits of the original bit length. -/
def digest (message : ByteArray) : ByteArray :=
  let bytes := padding .big message
  let s := (List.range' 0 (bytes.size/64)).foldl (fun h i => compress h bytes (i*64)) initial
  [s.a, s.b, s.c, s.d, s.e].foldl writeWord .empty

def Words.toArray (s : Words) := #[s.a, s.b, s.c, s.d, s.e]

private theorem load_eq (bytes : ByteArray) (off : Nat) : Internal.readUInt32 .big bytes off = load bytes off := by
  simp only [Internal.readUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

private theorem write_eq (acc : ByteArray) (w : UInt32) : Internal.appendUInt32 .big acc w = writeWord acc w := by
  simp only [Internal.appendUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

private abbrev Registers := UInt32 × UInt32 × UInt32 × UInt32 × UInt32

private def registers (s : Words) : Registers := (s.a, s.b, s.c, s.d, s.e)

private def step (w : Array UInt32) (r : Registers) (i : Nat) : Registers :=
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let d := r.2.2.2.1
  let e := r.2.2.2.2
  let fk : UInt32 × UInt32 := if i < 20 then
      ((b &&& c) ||| ((b ^^^ 0xffffffff) &&& d), 0x5a827999)
    else if i < 40 then (b ^^^ c ^^^ d, 0x6ed9eba1)
    else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
    else (b ^^^ c ^^^ d, 0xca62c1d6)
  (Internal.rotateLeft32 a 5 + fk.1 + e + fk.2 + w[i]!, a, Internal.rotateLeft32 b 30, c, d)

private theorem step_eq (bytes : ByteArray) (off i : Nat) (hi : i < 80) (s : Words) :
    step (schedule bytes off) (registers s) i = registers (round s i (wordAt bytes off i)) := by
  simp only [step, registers, round, phase, constant, schedule_word bytes off i hi,
    show s.b ^^^ 0xffffffff = ~~~s.b from UInt32.xor_neg_one]
  by_cases h20 : i < 20 <;> by_cases h40 : i < 40 <;> by_cases h60 : i < 60 <;>
    simp only [h20, h40, h60, ↓reduceIte] <;> rfl

set_option maxRecDepth 4096 in
theorem compress_eq (s : Words) (bytes : ByteArray) (off : Nat) :
    SHA1.compress s.toArray bytes off = (compress s bytes off).toArray := by
  have extend_eq (w : Array UInt32) (i : Nat) :
      Internal.rotateLeft32 (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1 = extend w i := rfl
  unfold SHA1.compress
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure, load_eq, extend_eq]
  let feed (r : Registers) := #[s.a + r.1, s.b + r.2.1, s.c + r.2.2.1, s.d + r.2.2.2.1, s.e + r.2.2.2.2]
  change feed ((List.range' 0 80).foldl (step (schedule bytes off)) (registers s)) = _
  have scan (ns : List Nat) (bound : ∀ i ∈ ns, i < 80) (t : Words) :
      ns.foldl (step (schedule bytes off)) (registers t) =
      registers (ns.foldl (fun t i => round t i (wordAt bytes off i)) t) := by
    induction ns generalizing t with
    | nil => rfl
    | cons i ns ih =>
      simp only [List.foldl_cons, step_eq bytes off i (bound i (.head _))]
      exact ih (fun j hj => bound _ (.tail _ hj)) _
  exact congrArg feed (scan _ (fun i hi => by simpa using hi) s)

theorem hash_eq (message : ByteArray) : SHA1.hash message = digest message := by
  have iv : SHA1.initial = initial.toArray := rfl
  simp only [SHA1.hash, padding_eq, iv, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  have scan := foldMap Words.toArray (fun s i => SHA1.compress s (padding .big message) (i*64))
    (fun s i => compress s (padding .big message) (i*64)) (fun s i => compress_eq s _ _)
    (List.range' 0 ((padding .big message).size/64)) initial
  rw [scan]
  simp only [digest, Words.toArray, show Internal.appendUInt32 .big = writeWord from funext fun b => funext (write_eq b)]
  rfl

theorem digest_size (message : ByteArray) : (digest message).size = 20 := by
  have width (acc : ByteArray) (w : UInt32) : (writeWord acc w).size = acc.size + 4 := by
    simp [writeWord, List.range_succ, ByteArray.size_push]
  simp [digest, width]

end LeanMiniscript.Bitcoin.SHA1.Fips
