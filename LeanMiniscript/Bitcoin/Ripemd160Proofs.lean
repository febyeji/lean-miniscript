import LeanMiniscript.Bitcoin.Sha256Proofs

namespace LeanMiniscript.Bitcoin.Ripemd160
open LeanHash160 HashBlocks

/-- The five 32-bit working registers in one RIPEMD-160 lane. -/
structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

private def initial : Words := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

-- The message permutations and rotate counts are in pseudocode order.
private def leftOrder : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

private def rightOrder : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

private def leftRotate : Array Nat := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

private def rightRotate : Array Nat := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

private def leftK : Array UInt32 := #[0,0x5a827999,0x6ed9eba1,0x8f1bbcdc,0xa953fd4e]
private def rightK : Array UInt32 := #[0x50a28be6,0x5c4dd124,0x6d703ef3,0x7a6d76e9,0]

private def rol (x : UInt32) (n : Nat) : UInt32 :=
  if n % 32 = 0 then x else (x <<< UInt32.ofNat (n%32)) ||| (x >>> UInt32.ofNat (32-n%32))

private def f : Nat → UInt32 → UInt32 → UInt32 → UInt32
  | 0, x, y, z => x ^^^ y ^^^ z
  | 1, x, y, z => (x &&& y) ||| ((~~~x) &&& z)
  | 2, x, y, z => (x ||| (~~~y)) ^^^ z
  | 3, x, y, z => (x &&& z) ||| (y &&& (~~~z))
  | _, x, y, z => x ^^^ (y ||| (~~~z))

def round (t : Words) (group : Nat) (word k : UInt32) (rotate : Nat) : Words :=
  let b := rol (t.a + f group t.b t.c t.d + word + k) rotate + t.e
  ⟨t.e, b, t.b, rol t.c 10, t.d⟩

private def wordAt (b : ByteArray) (off i : Nat) : UInt32 :=
  (List.range 4).foldl (fun w j => w ||| ((b.get! (off+i*4+j)).toUInt32 <<< UInt32.ofNat (8*j))) 0

private def left (b : ByteArray) (off : Nat) (s : Words) (j : Nat) :=
  round s (j/16) (wordAt b off leftOrder[j]!) leftK[j/16]! leftRotate[j]!

private def right (b : ByteArray) (off : Nat) (s : Words) (j : Nat) :=
  round s ((79-j)/16) (wordAt b off rightOrder[j]!) rightK[j/16]! rightRotate[j]!

def compress (s : Words) (b : ByteArray) (off : Nat) : Words :=
  let l := (List.range' 0 80).foldl (left b off) s
  let r := (List.range' 0 80).foldl (right b off) s
  ⟨s.b + l.c + r.d, s.c + l.d + r.e, s.d + l.e + r.a, s.e + l.a + r.b, s.a + l.b + r.c⟩

private def writeWord (acc : ByteArray) (w : UInt32) : ByteArray :=
  (List.range 4).foldl (fun a j => a.push (((w >>> UInt32.ofNat (8*j)) &&& 255).toUInt8)) acc

def digest (b : ByteArray) : ByteArray :=
  let bytes := padding .little b
  let s := (List.range' 0 (bytes.size/64)).foldl (fun h i => compress h bytes (i*64)) initial
  [s.a, s.b, s.c, s.d, s.e].foldl writeWord .empty

private def state (s : Words) := (hashImpl% RIPEMD160 State.mk) s.a s.b s.c s.d s.e
private def lane (s : Words) := (hashImpl% RIPEMD160 Lane.mk) s.a s.b s.c s.d s.e

private theorem rotate_eq (x : UInt32) (n : Nat) : Internal.rotateLeft32 x n = rol x n := by
  simp only [Internal.rotateLeft32, rol, beq_iff_eq]

private theorem function_eq (g : Nat) (x y z : UInt32) :
    (hashImpl% RIPEMD160 roundFunction) g x y z = f g x y z := by
  unfoldHashImpl RIPEMD160 roundFunction
  unfoldHashImpl RIPEMD160 complement
  unfold f
  split <;> simp only [show (0xffffffff : UInt32) = -1 from rfl, UInt32.xor_neg_one]

theorem round_eq (s : Words) (g : Nat) (w k : UInt32) (n : Nat) :
    (hashImpl% RIPEMD160 Lane.next) (lane s) g w k n = lane (round s g w k n) := by
  unfoldHashImpl RIPEMD160 Lane.next
  simp only [function_eq, rotate_eq, round, lane]

private theorem read_eq (b : ByteArray) (off i : Nat) :
    Internal.readUInt32 .little b (off+i*4) = wordAt b off i := by
  simp only [Internal.readUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

private theorem write_eq (a : ByteArray) (w : UInt32) : Internal.appendUInt32 .little a w = writeWord a w := by
  simp only [Internal.appendUInt32, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rfl

private theorem permutation_index (t : Array Nat) (checked : t.all (· < 16) = true)
    (j : Nat) (bound : j < t.size) : t[j]! < 16 := by
  simpa only [getElem!_pos t j bound, decide_eq_true_eq] using Array.all_eq_true.mp checked j bound

private theorem leftBound (i : Nat) (h : i < 80) : leftOrder[i]! < 16 :=
  permutation_index leftOrder (by decide +kernel) i h

private theorem rightBound (i : Nat) (h : i < 80) : rightOrder[i]! < 16 :=
  permutation_index rightOrder (by decide +kernel) i h

theorem compress_eq (s : Words) (b : ByteArray) (off : Nat) :
    (hashImpl% RIPEMD160 compressBlock) (state s) b off = state (compress s b off) := by
  let words := (List.range' 0 16).foldl (fun (a : Array UInt32) i => a.set! i (wordAt b off i)) (Array.replicate 16 0)
  have filled : ArrayPrefix 16 (wordAt b off) words 16 :=
    fillPrefix (wordAt b off) _ 0 16 _ ⟨rfl,by omega⟩ (by decide) (by intros; rfl)
  let step (p : (hashImpl% RIPEMD160 Lane) × (hashImpl% RIPEMD160 Lane)) (j : Nat) :=
    ((hashImpl% RIPEMD160 Lane.next) p.1 (j/16) words[leftOrder[j]!]! leftK[j/16]! leftRotate[j]!,
     (hashImpl% RIPEMD160 Lane.next) p.2 (4-j/16) words[rightOrder[j]!]! rightK[j/16]! rightRotate[j]!)
  have run (ns : List Nat) (bound : ∀ i ∈ ns, i < 80) (l r : Words) :
      ns.foldl step (lane l, lane r) = (lane (ns.foldl (left b off) l), lane (ns.foldl (right b off) r)) := by
    induction ns generalizing l r with
    | nil => rfl
    | cons j ns ih =>
      have hj := bound j (.head _)
      have group : 4-j/16 = (79-j)/16 := by omega
      simp only [List.foldl_cons, step, round_eq, group, left, right,
        filled.2 _ (leftBound j hj), filled.2 _ (rightBound j hj)]
      apply ih
      exact fun k hk => bound k (.tail _ hk)
  let feed (p : (hashImpl% RIPEMD160 Lane) × (hashImpl% RIPEMD160 Lane)) :=
    (hashImpl% RIPEMD160 State.mk)
      (s.b + (hashImpl% RIPEMD160 Lane.c) p.1 + (hashImpl% RIPEMD160 Lane.d) p.2)
      (s.c + (hashImpl% RIPEMD160 Lane.d) p.1 + (hashImpl% RIPEMD160 Lane.e) p.2)
      (s.d + (hashImpl% RIPEMD160 Lane.e) p.1 + (hashImpl% RIPEMD160 Lane.a) p.2)
      (s.e + (hashImpl% RIPEMD160 Lane.a) p.1 + (hashImpl% RIPEMD160 Lane.b) p.2)
      (s.a + (hashImpl% RIPEMD160 Lane.b) p.1 + (hashImpl% RIPEMD160 Lane.c) p.2)
  unfoldHashImpl RIPEMD160 compressBlock
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure, read_eq,
    show (hashImpl% RIPEMD160 leftWordOrder) = leftOrder from rfl,
    show (hashImpl% RIPEMD160 rightWordOrder) = rightOrder from rfl,
    show (hashImpl% RIPEMD160 leftConstants) = leftK from rfl,
    show (hashImpl% RIPEMD160 rightConstants) = rightK from rfl,
    show (hashImpl% RIPEMD160 leftRotations) = leftRotate from rfl,
    show (hashImpl% RIPEMD160 rightRotations) = rightRotate from rfl,
    show ([0:16] : Std.Legacy.Range).size = 16 from rfl,
    show ([0:80] : Std.Legacy.Range).size = 80 from rfl]
  have eq := congrArg feed (run (List.range' 0 80) (fun i hi => by simpa using hi) s s)
  exact eq

theorem hash_eq (b : ByteArray) : RIPEMD160.hash b = digest b := by
  have iv : (hashImpl% RIPEMD160 initialState) = state initial := rfl
  simp only [RIPEMD160.hash, padding_eq, iv, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  rw [foldMap state (fun s i => (hashImpl% RIPEMD160 compressBlock) s (padding .little b) (i*64))
    (fun s i => compress s (padding .little b) (i*64)) (fun s i => compress_eq s _ _)
    (List.range' 0 ((padding .little b).size/64)) initial]
  unfoldHashImpl RIPEMD160 State.toBytes
  simp only [digest, state, show Internal.appendUInt32 .little = writeWord from funext fun a => funext (write_eq a)]

theorem hash160_eq (b : ByteArray) : LeanHash160.hash160 b = digest (Sha256.digest b) := by
  simp [LeanHash160.hash160, hash_eq, Sha256.hash_eq]

end LeanMiniscript.Bitcoin.Ripemd160
