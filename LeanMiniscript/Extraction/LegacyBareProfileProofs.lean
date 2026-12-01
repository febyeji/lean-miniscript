import LeanMiniscript.Extraction.LegacySpendObligationProofs
import LeanMiniscript.Extraction.LegacyKeyHashObligationProofs
import LeanMiniscript.Extraction.LegacyMultiObligationProofs

namespace LeanMiniscript.Miniscript.Legacy

private theorem standardTemplates (f : CoreFragment) (allowed : bareStandardTemplate f = true) :
    Scope.pk.includes f ∨ Scope.pkh.includes f ∨ Scope.multi.includes f := by
  cases f <;> try contradiction
  case c inner =>
    cases inner <;> try contradiction
    case pk_k k => exact .inl ⟨k,rfl⟩
    case pk_h k => exact .inr (.inl ⟨k,rfl⟩)
  case multi k keys => exact .inr (.inr ⟨k,keys,rfl⟩)

/-- Every output of the standard bare compiler has all four concrete
spend properties. The consensus-only bare compiler has a wider domain. -/
theorem standardBare_claim {f} (s : Spend .bare f) (run : Run s) (key : Extraction.CoreKeyPathChecker)
    (standard : bareStandardTemplate f = true) (property : Property) : Claim s key property := by
  rcases standardTemplates f standard with pk | pkh | multi
  · cases property
    · exact pkSatisfaction .bare f pk s run key
    · exact pkDissatisfaction .bare f pk s run key
    · exact pkStandardCanonicalNonMalleability .bare f pk s run key
    · exact pkResourceLimits .bare f pk s run key
  · cases property
    · exact pkhSatisfaction .bare f pkh s run key
    · exact pkhDissatisfaction .bare f pkh s run key
    · exact pkhStandardCanonicalNonMalleability .bare f pkh s run key
    · exact pkhResourceLimits .bare f pkh s run key
  · cases property
    · exact multiSatisfaction .bare f multi s run key
    · exact multiDissatisfaction .bare f multi s run key
    · exact multiStandardCanonicalNonMalleability .bare f multi s run key
    · exact multiResourceLimits .bare f multi s run key

/-- Whole bare-profile uniqueness under the standard template and canonical
scriptSig requirements. The policy admits PK, PKH and at most three-key multisig. -/
theorem bareStandardCanonicalNonMalleability : Obligation .whole .bare .standardCanonicalNonMalleability := by
  intro f _ s run key args other frArgs frOther policy competitor generated reuse ok
  exact standardBare_claim s run key (policy.bareTemplate rfl) .standardCanonicalNonMalleability
    args other frArgs frOther policy competitor generated reuse ok

end LeanMiniscript.Miniscript.Legacy
