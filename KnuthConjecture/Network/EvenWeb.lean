import KnuthConjecture.Network.EvenRules

set_option autoImplicit false

/-! # The reduced system and its variables of degree one -/

namespace KnuthNet.Agreement

open KnuthMatrix

def out : Rule → Nat
  | .meet _ _ i _ => i
  | .copy i _ | .imp i _ => i

def uses (C : List Rule) (i : Nat) := (C.flatMap names).count i

def leaves (C : List Rule) (U : List Nat) := U.filter (fun i => uses C i == 1)

structure Web (C : List Rule) (U : List Nat) : Prop where
  nd : U.Nodup
  cover : C.flatMap names ⊆ U
  shape : ∀ r ∈ C, ∃ a b c p, r = .meet a b c p

def Hits (r : Rule) (a b c : Nat) (p : Bool) : Prop :=
  r = .meet a b c p ∨ r = .meet b a c p

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

theorem Hits.read (h : Hits r a b c p) : a ∈ names r := by
  rcases h with rfl|rfl <;> simp [names]

theorem Hits.swap (h : Hits r a b c p) : Hits r b a c p := Or.symm h

theorem Hits.out (h : Hits r a b c p) : Agreement.out r = c := by
  rcases h with rfl|rfl <;> rfl

theorem Hits.ok (h : Hits r a b c p) : Rule.ok z r ↔ z c = merge p (z a) (z b) := by
  rcases h with rfl|rfl
  · rfl
  simp [Rule.ok,merge,Bool.and_comm]

theorem Hits.mem (h : Hits r a b c p) : i ∈ names r ↔ i = a ∨ i = b ∨ i = c := by
  rcases h with rfl|rfl <;> simp [names,or_left_comm]

theorem Web.args (h : Web C U) (m : r ∈ C) (hi : i ∈ names r) : i ∈ U :=
  h.cover (List.mem_flatMap.mpr ⟨_,m,hi⟩)

theorem Web.output (h : Web C U) (m : r ∈ C) : out r ∈ names r := by
  obtain ⟨a,b,c,p,rfl⟩ := h.shape _ m
  simp [out,names]

theorem Web.role (h : Web C U) (m : r ∈ C) (hi : i ∈ names r) (ne : i ≠ out r) :
    ∃ b c p, Hits r i b c p := by
  obtain ⟨a,b,c,p,rfl⟩ := h.shape _ m
  simp only [names,List.mem_cons] at hi
  rcases hi with rfl|rfl|rfl|e
  · exact ⟨_,_,_,.inl rfl⟩
  · exact ⟨_,_,_,.inr rfl⟩
  · exact (ne rfl).elim
  contradiction

theorem Web.length (h : Web C U) : (C.flatMap names).length = 3 * C.length := by
  rw [List.length_flatMap,List.map_congr_left (show ∀ r ∈ C, (names r).length = 3 from by
    intro r m
    obtain ⟨a,b,c,p,rfl⟩ := h.shape _ m
    rfl),List.map_const']
  simp [Nat.mul_comm]

theorem Web.drop (h : Web C U) {r : Rule} (ne : i ∉ (C.erase r).flatMap names) :
    Web (C.erase r) (U.erase i) := by
  refine ⟨h.nd.erase _,?_,fun t mt => h.shape _ (List.erase_subset mt)⟩
  intro j hj
  obtain ⟨t,mt,ht⟩ := List.mem_flatMap.mp hj
  exact (List.mem_erase_of_ne (show j ≠ i from fun e => ne (e ▸ hj))).mpr
    (h.args (List.erase_subset mt) ht)

theorem visits (m : r ∈ C) :
    uses C i = (names r).count i + uses (C.erase r) i := by
  have pm := List.perm_cons_erase m
  unfold uses
  have e (T : List Rule) : (T.flatMap names).count i =
      (T.map (fun q => (names q).count i)).sum := by
    induction T with
    | nil => rfl
    | cons q T ih => rw [List.flatMap_cons,List.count_append,ih,List.map_cons,List.sum_cons]
      <;> omega
  rw [e,(pm.map (fun q => (names q).count i)).sum_nat,List.map_cons,List.sum_cons,← e]

theorem unique (u : uses C i = 1) (m : r ∈ C) (e : i ∈ names r) :
    (names r).count i = 1 ∧ i ∉ (C.erase r).flatMap names := by
  have := List.count_pos_iff.mpr e
  rw [visits m] at u
  exact ⟨by omega,List.count_eq_zero.mp (by unfold uses at *;omega)⟩

theorem only (u : uses C i = 1) (m : r ∈ C) (e : i ∈ names r)
    (n : s ∈ C) (k : i ∈ names s) : s = r := by
  apply Classical.byContradiction
  intro ne
  exact (unique u m e).2 (List.mem_flatMap.mpr ⟨s,(List.mem_erase_of_ne ne).mpr n,k⟩)

theorem Web.many (h : Web C U) (live : U ⊆ C.flatMap names) :
    2 * U.length ≤ (leaves C U).length + 3 * C.length := by
  let L := leaves C U
  let R := U.filter (fun i => !(uses C i == 1))
  have p : (L ++ R).Perm U := List.filter_append_perm _ _
  have small (i) (hi : i ∈ L) : 1 ≤ (C.flatMap names).count i := by
    exact Nat.le_of_eq (eq_of_beq (List.mem_filter.mp hi).2).symm
  have big (i) (hi : i ∈ R) : 2 ≤ (C.flatMap names).count i := by
    obtain ⟨hm,ne⟩ := List.mem_filter.mp hi
    have := List.count_pos_iff.mpr (live hm)
    simp [uses] at ne
    omega
  have e := (p.map (fun i => (C.flatMap names).count i)).sum_nat
  rw [List.map_append,List.sum_append,excess_count _ _ 1 small,excess_count _ _ 2 big,
    count_over_subset h.nd] at e
  have := List.length_filter_le (fun i => U.contains i) (C.flatMap names)
  rw [h.length] at this
  have l := p.length_eq
  rw [List.length_append] at l
  change 2 * U.length ≤ L.length + _
  omega

end KnuthNet.Agreement
