import LeanMiniscript.Bitcoin.Serialization

namespace LeanMiniscript.Bitcoin.SighashFields

def concat (fields : List ByteArray) := fields.foldr (· ++ ·) ByteArray.empty

def uintLE (width n : Nat) : ByteArray := ⟨(unsignedLE width n).toArray⟩

theorem foldListFields {α : Type} (items : List α) (field : α → ByteArray) (acc : ByteArray) :
    items.foldl (fun bytes x => bytes ++ field x) acc = acc ++ concat (items.map field) := by
  induction items generalizing acc with
  | nil => simp [concat]
  | cons x xs ih => simp [concat, ih, ByteArray.append_assoc]

theorem foldFields {α : Type} (xs : Array α) (field : α → ByteArray) :
    xs.foldl (fun bytes x => bytes ++ field x) ByteArray.empty = concat (xs.toList.map field) := by
  rw [← Array.foldl_toList, foldListFields, ByteArray.empty_append]

theorem uintLE_append (n m a b : Nat) :
    ByteArray.mk ((unsignedLE n a ++ unsignedLE m b).toArray) =
      uintLE n a ++ uintLE m b := by
  ext1
  simp [uintLE]

end LeanMiniscript.Bitcoin.SighashFields
