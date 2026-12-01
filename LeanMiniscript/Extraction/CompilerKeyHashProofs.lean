import LeanMiniscript.Extraction.MiniscriptCompilation
import LeanMiniscript.Miniscript.CompilePushBoundsProofs
import LeanMiniscript.Properties.ResourceBoundsProofs

namespace LeanMiniscript.Extraction
open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Properties

mutual
/-- Agreement at the compiler's PKH leaves gives identical instructions,
including terminal VERIFY replacements and the order of threshold children. -/
theorem compile_eq_on_keyHashes (a b : PubKey → Hash160) (f : CoreFragment)
    (same : ∀ k ∈ f.keyHashInputs, a k = b k) : compileWithKeyHash a f = compileWithKeyHash b f := by
  cases f with
  | zero | one | pk_k | older | after | sha256 | hash256 | ripemd160 | hash160 | multi | multi_a => rfl
  | pk_h k => simp [compileWithKeyHash, same k (.head _)]
  | a x | s x | c x | d x | v x | j x | n x => simp only [compileWithKeyHash, compile_eq_on_keyHashes a b x same]
  | and_v x y | and_b x y | or_b x y | or_c x y | or_d x y | or_i x y =>
    have hx := compile_eq_on_keyHashes a b x (fun k m => same k (by simp [CoreFragment.keyHashInputs,m]))
    have hy := compile_eq_on_keyHashes a b y (fun k m => same k (by simp [CoreFragment.keyHashInputs,m]))
    simp only [compileWithKeyHash, hx, hy]
  | andor x y z =>
    have hx := compile_eq_on_keyHashes a b x (fun k m => same k (by simp [CoreFragment.keyHashInputs,m]))
    have hy := compile_eq_on_keyHashes a b y (fun k m => same k (by simp [CoreFragment.keyHashInputs,m]))
    have hz := compile_eq_on_keyHashes a b z (fun k m => same k (by simp [CoreFragment.keyHashInputs,m]))
    simp only [compileWithKeyHash, hx, hy, hz]
  | thresh k xs => simp only [compileWithKeyHash, thresh_eq a b xs same]

private theorem thresh_eq (a b : PubKey → Hash160) (xs : List CoreFragment)
    (same : ∀ k ∈ CoreFragment.keyHashInputsList xs, a k = b k) :
    compileThreshWithKeyHash a xs = compileThreshWithKeyHash b xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := compile_eq_on_keyHashes a b x (fun k m => same k (List.mem_append_left _ m))
    have t := threshTail_eq a b xs (fun k m => same k (List.mem_append_right _ m))
    simp only [compileThreshWithKeyHash,h,t]

private theorem threshTail_eq (a b : PubKey → Hash160) (xs : List CoreFragment)
    (same : ∀ k ∈ CoreFragment.keyHashInputsList xs, a k = b k) :
    compileThreshTailWithKeyHash a xs = compileThreshTailWithKeyHash b xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := compile_eq_on_keyHashes a b x (fun k m => same k (List.mem_append_left _ m))
    have t := threshTail_eq a b xs (fun k m => same k (List.mem_append_right _ m))
    simp only [compileThreshTailWithKeyHash,h,t]
end

variable [PrimitiveModel]

private theorem extendWidths (f : CoreFragment) (width : ∀ k ∈ f.keyHashInputs, (modelKeyHash k).size = 20) :
    ∃ h : PubKey → Hash160, compileWithKeyHash h f = compile f ∧ ∀ k, (h k).size = 20 := by
  classical
  let h (k : PubKey) := if k ∈ f.keyHashInputs then modelKeyHash k else concreteKeyHash k
  exact ⟨h, compile_eq_on_keyHashes h modelKeyHash f (by intro k m; simp [h,m]),
    fun k => by by_cases m : k ∈ f.keyHashInputs <;> simp [h,m, width]⟩

theorem compiled_pushes_on_keyHashes {ctx f} (width : ∀ k ∈ CoreFragment.keyHashInputs f, (modelKeyHash k).size = 20)
    (valid : f.WellFormed ctx) : ∀ e ∈ compile f, e.pushSize ≤ 33 := by
  obtain ⟨h, eq, sized⟩ := extendWidths f width
  rw [← eq]
  exact compileWithKeyHash_pushSize_le h (fun k => by rw [sized]; decide) valid

theorem compiled_size_on_keyHashes {f : CoreFragment} (width : ∀ k ∈ f.keyHashInputs, (modelKeyHash k).size = 20) :
    resourceSerializedScriptSize f = Script.serializedScriptSize (compile f) := by
  obtain ⟨h, eq, sized⟩ := extendWidths f width
  rw [← eq]
  exact resourceSerializedScriptSize_eq_compileWithKeyHash h sized f

theorem CompiledScriptBytes.of_concrete {f : CoreFragment} {bytes : ByteArray}
    (serialized : serializeScript (compileConcrete f) = .ok bytes)
    (used : ∀ k ∈ f.keyHashInputs, modelKeyHash k = concreteKeyHash k) : CompiledScriptBytes f bytes := by
  refine ⟨?_, fun k m => (used k m) ▸ concreteKeyHash_size k⟩
  change serializeScript (compileWithKeyHash modelKeyHash f) = .ok bytes
  rw [compile_eq_on_keyHashes modelKeyHash concreteKeyHash f used]
  exact serialized

theorem CompiledScriptBytes.of_hash160_width {f : CoreFragment} {bytes : ByteArray}
    (serialized : serializeScript (compile f) = .ok bytes) (width : ∀ data, (Script.hash160 data).size = 20) :
    CompiledScriptBytes f bytes := ⟨serialized, fun k _ => width k.bytes⟩

end LeanMiniscript.Extraction
