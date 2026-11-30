import LeanMiniscript.Bitcoin.HashBlockProofs
import LeanMiniscript.Bitcoin.LegacySighash
import LeanMiniscript.Bitcoin.TaggedHash

namespace LeanMiniscript.Bitcoin.Sha256

open LeanHash160 HashBlocks

/-- Register order a through h in FIPS 180-4 §6.2.2. UInt32 addition
supplies the specified addition modulo 2^32. -/
structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def initial : Words :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rot (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> UInt32.ofNat n) ||| (x <<< UInt32.ofNat (32 - n))

private def load (bytes : ByteArray) (off : Nat) : UInt32 :=
  (List.range 4).foldl (fun w i => (w <<< 8) ||| (bytes.get! (off + i)).toUInt32) 0

private def expansion (y b x d : UInt32) : UInt32 :=
  let sigma0 := rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)
  let sigma1 := rot y 17 ^^^ rot y 19 ^^^ (y >>> 10)
  sigma1 + b + sigma0 + d

private def extendWord (w : Array UInt32) (i : Nat) : UInt32 :=
  expansion w[i - 2]! w[i - 7]! w[i - 15]! w[i - 16]!

/-- Sixteen big-endian message words followed by the 48 recurrence words. -/
def schedule (bytes : ByteArray) (off : Nat) : Array UInt32 :=
  let first := (List.range' 0 16).foldl (fun w i => w.set! i (load bytes (off + i * 4)))
    (Array.replicate 64 0)
  (List.range' 16 48).foldl (fun w i => w.set! i (extendWord w i)) first

/-- FIPS 180-4 §6.2.2, step 1. The recurrence reads only lower
indices. Its first sixteen values are big-endian input words. -/
def wordAt (bytes : ByteArray) (off i : Nat) : UInt32 :=
  if i < 16 then load bytes (off + i * 4) else
    expansion (wordAt bytes off (i - 2)) (wordAt bytes off (i - 7))
      (wordAt bytes off (i - 15)) (wordAt bytes off (i - 16))
termination_by i

theorem schedule_word (bytes : ByteArray) (off i : Nat) (bound : i < 64) :
    (schedule bytes off)[i]! = wordAt bytes off i := by
  let atWord := wordAt bytes off
  have init : ArrayPrefix 64 atWord (Array.replicate 64 0) 0 := ⟨rfl, by omega⟩
  have first := fillPrefix atWord (fun _ j => load bytes (off+j*4)) 0 16 _ init (by decide)
    (fun j _ _ hj _ => by simp [atWord, wordAt, hj])
  have full := fillPrefix atWord extendWord 16 48 _ first (by decide) (by
    intro j a lo _ pre
    unfold atWord
    rw [wordAt, if_neg (by omega)]
    simp only [extendWord, pre.2 (j-2) (by omega), pre.2 (j-7) (by omega),
      pre.2 (j-15) (by omega), pre.2 (j-16) (by omega), atWord])
  exact full.2 i bound

def round (s : Words) (w k : UInt32) : Words :=
  let sigma0 := rot s.a 2 ^^^ rot s.a 13 ^^^ rot s.a 22
  let sigma1 := rot s.e 6 ^^^ rot s.e 11 ^^^ rot s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let t1 := s.h + sigma1 + ch + k + w
  let t2 := sigma0 + maj
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def compress (s : Words) (bytes : ByteArray) (off : Nat) : Words :=
  let t := (List.range' 0 64).foldl (fun t i => round t (wordAt bytes off i) constants[i]!) s
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

private def writeWord (acc : ByteArray) (w : UInt32) : ByteArray :=
  (List.range 4).foldl (fun b i => b.push (((w >>> UInt32.ofNat (8*(3-i))) &&& 255).toUInt8)) acc

def digest (message : ByteArray) : ByteArray :=
  let bytes := padding .big message
  let s := (List.range' 0 (bytes.size/64)).foldl (fun h i => compress h bytes (i*64)) initial
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].foldl writeWord .empty

private def state (s : Words) := (hashImpl% SHA256 State.mk) s.a s.b s.c s.d s.e s.f s.g s.h
private def working (s : Words) := (hashImpl% SHA256 WorkingState.mk) s.a s.b s.c s.d s.e s.f s.g s.h

theorem round_eq (s : Words) (w k : UInt32) :
    (hashImpl% SHA256 WorkingState.next) (working s) w k = working (round s w k) := by
  have mask : s.e ^^^ 0xffffffff = ~~~s.e := UInt32.xor_neg_one
  unfold round
  unfoldHashImpl SHA256 WorkingState.next
  unfoldHashImpl SHA256 choose
  simp only [working, mask]
  rfl

private theorem load_eq (bytes : ByteArray) (off : Nat) : Internal.readUInt32 .big bytes off = load bytes off := by
  simp only [Internal.readUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

private theorem write_eq (acc : ByteArray) (w : UInt32) : Internal.appendUInt32 .big acc w = writeWord acc w := by
  simp only [Internal.appendUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

theorem compress_eq (s : Words) (bytes : ByteArray) (off : Nat) :
    (hashImpl% SHA256 compressBlock) (state s) bytes off = state (compress s bytes off) := by
  have ex (w : Array UInt32) (i : Nat) :
      (hashImpl% SHA256 smallSigma1) w[i-2]! + w[i-7]! + (hashImpl% SHA256 smallSigma0) w[i-15]! + w[i-16]! = extendWord w i := rfl
  have ks : (hashImpl% SHA256 roundConstants) = constants := rfl
  have run (ns : List Nat) (bound : ∀ i ∈ ns, i < 64) (t : Words) :
      ns.foldl (fun a i => (hashImpl% SHA256 WorkingState.next) a (schedule bytes off)[i]! constants[i]!) (working t) =
      working (ns.foldl (fun a i => round a (wordAt bytes off i) constants[i]!) t) := by
    induction ns generalizing t with
    | nil => rfl
    | cons i ns ih =>
      simp only [List.foldl_cons, round_eq, schedule_word bytes off i (bound i (.head _))]
      apply ih
      exact fun j hj => bound j (.tail _ hj)
  let feed (t : hashImpl% SHA256 WorkingState) := (hashImpl% SHA256 State.mk)
    (s.a + (hashImpl% SHA256 WorkingState.a) t) (s.b + (hashImpl% SHA256 WorkingState.b) t)
    (s.c + (hashImpl% SHA256 WorkingState.c) t) (s.d + (hashImpl% SHA256 WorkingState.d) t)
    (s.e + (hashImpl% SHA256 WorkingState.e) t) (s.f + (hashImpl% SHA256 WorkingState.f) t)
    (s.g + (hashImpl% SHA256 WorkingState.g) t) (s.h + (hashImpl% SHA256 WorkingState.h) t)
  unfoldHashImpl SHA256 compressBlock
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, load_eq, ex, ks]
  exact congrArg feed (run (List.range' 0 64) (fun i hi => by simpa using hi) s)

theorem hash_eq (message : ByteArray) : SHA256.hash message = digest message := by
  have iv : (hashImpl% SHA256 initialState) = state initial := rfl
  simp only [SHA256.hash, padding_eq, iv, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  have scan := foldMap state (fun s i => (hashImpl% SHA256 compressBlock) s (padding .big message) (i*64))
    (fun s i => compress s (padding .big message) (i*64)) (fun s i => compress_eq s _ _)
    (List.range' 0 ((padding .big message).size/64)) initial
  rw [scan]
  unfoldHashImpl SHA256 State.toBytes
  simp only [digest, state, show Internal.appendUInt32 .big = writeWord from funext fun b => funext (write_eq b)]

theorem double_eq (b : ByteArray) : doubleSHA256 b = digest (digest b) := by simp [doubleSHA256, hash_eq]

theorem tagged_eq (tag : String) (b : ByteArray) :
    taggedHash tag b = digest (digest tag.toUTF8 ++ digest tag.toUTF8 ++ b) := by simp [taggedHash, hash_eq]

end LeanMiniscript.Bitcoin.Sha256
