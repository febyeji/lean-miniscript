import LeanMiniscript.Bitcoin.DeserializationProofs

namespace LeanMiniscript.Bitcoin.Wire

/-- Byte i is the ith base-256 digit, least significant first. -/
def little (width value : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofNat (value / 256^i))

theorem unsignedLE_eq (width value : Nat) : unsignedLE width value = little width value := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    simp only [unsignedLE, ih, little, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The discriminator uses the shortest permitted width. The eight-byte
case encodes the low 64 bits on inputs beyond Bitcoin's uint64 domain. -/
def sizePrefix (n : Nat) : List UInt8 :=
  if n < 253 then [UInt8.ofNat n]
  else if n < 2^16 then 253 :: little 2 n
  else if n < 2^32 then 254 :: little 4 n
  else 255 :: little 8 n

theorem compactSize_eq (n : Nat) : compactSize n = sizePrefix n := by
  simp only [compactSize, sizePrefix, unsignedLE_eq]
  have small : n ≤ 65535 ↔ n < 2^16 := by omega
  have medium : n ≤ 4294967295 ↔ n < 2^32 := by omega
  simp only [small, medium]

/-- A successful read consumes exactly the shortest positional encoding
of a uint64 and preserves all bytes that follow it. -/
theorem readSize_iff (bytes rest : List UInt8) (n : Nat) :
    readCompactSize bytes = .ok (n, rest) ↔ bytes = sizePrefix n ++ rest ∧ n < 2^64 := by
  rw [← compactSize_eq]
  exact ⟨readCompactSize_ok, fun ⟨eq, bound⟩ => eq ▸ readCompactSize_compactSize bound rest⟩

def vector (b : ByteArray) := sizePrefix b.size ++ b.data.toList
def outpoint (o : OutPoint) := o.txid.data.toList ++ little 4 o.index.toNat
def input (i : TxInput) := outpoint i.previousOutput ++ vector i.scriptSig ++ little 4 i.sequence.toNat
def output (o : TxOutput) := little 8 o.amount.toNat ++ vector o.scriptPubKey

theorem vector_eq (b : ByteArray) : (serializeByteVector b).data.toList = vector b := by
  simp [serializeByteVector, vector, compactSize_eq]

theorem outpoint_eq (o : OutPoint) : (serializeOutPoint o).data.toList = outpoint o := by
  simp [serializeOutPoint, outpoint, unsignedLE_eq]

theorem input_eq (i : TxInput) : (serializeTxInput i).data.toList = input i := by
  simp [serializeTxInput, input, unsignedLE_eq, outpoint_eq, vector_eq]

theorem output_eq (o : TxOutput) : (serializeTxOutput o).data.toList = output o := by
  simp [serializeTxOutput, output, unsignedLE_eq, vector_eq]

private theorem fold_eq {α : Type} (xs : List α) (f : α → ByteArray) (b : ByteArray) :
    (xs.foldl (fun acc x => acc ++ f x) b).data.toList =
    b.data.toList ++ xs.flatMap (fun x => (f x).data.toList) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

theorem witness_eq (items : List ByteArray) : (serializeWitness items).data.toList =
    sizePrefix items.length ++ items.flatMap vector := by
  simp [serializeWitness, fold_eq, vector_eq, compactSize_eq]

theorem transaction_eq (tx : Transaction) : (serializeTransaction tx).data.toList =
    little 4 tx.version.toNat ++ sizePrefix tx.inputs.size ++ tx.inputs.toList.flatMap input ++
    sizePrefix tx.outputs.size ++ tx.outputs.toList.flatMap output ++ little 4 tx.locktime.toNat := by
  simp [serializeTransaction, unsignedLE_eq, compactSize_eq, ← Array.foldl_toList,
    fold_eq, input_eq, output_eq]

end LeanMiniscript.Bitcoin.Wire
