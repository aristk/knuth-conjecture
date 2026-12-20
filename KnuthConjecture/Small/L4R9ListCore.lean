import KnuthConjecture.Small.L4ActualGraphCounts

set_option autoImplicit false
namespace L4R9ListCore
open L4Parity
open L4ActualGraphCounts

/-- Distinct-list subset cardinality, proved by deleting one occurrence. -/
theorem nodup_subset_length_le
    {α : Type} [DecidableEq α] :
    ∀ xs ys : List α,
      xs.Nodup →
      (∀ a, a ∈ xs → a ∈ ys) →
      xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil =>
      intro ys hnodup hsub
      simp
  | cons a xs ih =>
      intro ys hnodup hsub
      have ha : a ∈ ys := hsub a (by simp)
      have hparts := List.nodup_cons.mp hnodup
      have htailNodup : xs.Nodup := hparts.2
      have htailSub :
          ∀ b, b ∈ xs → b ∈ ys.erase a := by
        intro b hb
        have hba : b ≠ a := by
          intro heq
          subst b
          exact hparts.1 hb
        exact
          (List.mem_erase_of_ne hba).mpr
            (hsub b (by simp [hb]))
      have hle := ih (ys.erase a) htailNodup htailSub
      have hlenErase := List.length_erase_of_mem ha
      have hypos : 0 < ys.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

/-- The physical positions occupied by xorLike gates. -/
def xorPositions (c : Circuit) : List Nat :=
  (List.range c.length).filter
    (fun k => L4Parity.isXorGateB (c.getD k GATE_DEFAULT))

/-- Reading all valid positions with `getD` reconstructs the list. -/
theorem map_getD_range
    {α : Type} (xs : List α) (d : α) :
    (List.range xs.length).map (fun k => xs.getD k d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Position-count and gate-definition-count forms of XOR counting agree. -/
theorem xorPositions_length_filter
    (c : Circuit) :
    (xorPositions c).length =
      (c.filter L4Parity.isXorGateB).length := by
  unfold xorPositions
  have hmap := map_getD_range c GATE_DEFAULT
  have hfilter :=
    filter_map_length
      (List.range c.length)
      (fun k => c.getD k GATE_DEFAULT)
      L4Parity.isXorGateB
  rw [hmap] at hfilter
  exact hfilter.symm

/-- `Xcount` is exactly the number of xorLike gate positions. -/
theorem xorPositions_length
    (c : Circuit) :
    (xorPositions c).length = Xcount c := by
  rw [xorPositions_length_filter]
  induction c with
  | nil => rfl
  | cons gd rest ih =>
      cases hfn : gd.fn with
      | xorLike a =>
          simp [L4Parity.isXorGateB, hfn, Xcount, ih]
      | andLike a b cc =>
          simp [L4Parity.isXorGateB, hfn, Xcount, ih]

 theorem mem_xorPositions
    (c : Circuit) {k : Nat}
    (hk : k < c.length)
    {a : Bool}
    (hfn :
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) :
    k ∈ xorPositions c := by
  have hfn' :
      ((c[k]?).getD GATE_DEFAULT).fn = GateFn.xorLike a := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_range.mpr hk
  · simp [L4Parity.isXorGateB, hfn']

theorem xorPositions_nodup (c : Circuit) :
    (xorPositions c).Nodup := by
  exact (List.nodup_range).filter _

 theorem nodup_xor_positions_length_le
    (c : Circuit)
    (ks : List Nat)
    (hnodup : ks.Nodup)
    (hxor :
      ∀ k, k ∈ ks →
        ∃ a : Bool,
          k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) :
    ks.length ≤ Xcount c := by
  have hsub : ∀ k, k ∈ ks → k ∈ xorPositions c := by
    intro k hk
    obtain ⟨a, hklt, hfn⟩ := hxor k hk
    exact mem_xorPositions c hklt hfn
  have hle := nodup_subset_length_le ks (xorPositions c) hnodup hsub
  rw [xorPositions_length] at hle
  exact hle

end L4R9ListCore
