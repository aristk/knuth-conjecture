import KnuthConjecture.Small.KnuthHeightLemma

set_option autoImplicit false
namespace KnuthOncePlus

/-- A set smaller than the primary domain misses a coordinate. -/
theorem exists_outside_list (n : Nat) (S : List Nat) (hS : S.length < n) :
    ∃ i, i < n ∧ i ∉ S := by
  apply Classical.byContradiction
  intro hnone
  have hsub : ∀ i, i ∈ List.range n → i ∈ S := by
    intro i hi
    apply Classical.byContradiction
    intro hnot
    exact hnone ⟨i, List.mem_range.mp hi, hnot⟩
  have hh := L4R9ListCore.nodup_subset_length_le (List.range n) S List.nodup_range hsub
  rw [List.length_range] at hh
  omega

end KnuthOncePlus
