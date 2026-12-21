import KnuthConjecture.Network.GuardForm

set_option autoImplicit false

/-! # Independent changes to the relative signs in the exceptional case -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {F : Int} {W U : List Nat} {rep : Nat → Nat} {w : Bits}

namespace FiveSection
variable (h : FiveSection σ τ t F W)
include h

theorem redundant (hg : Grouping σ τ W U rep) (guard : Guarded σ τ W t) :
    U ≠ [] := by
  intro e
  have move (z) (hz : Shift σ z ∧ t z = false) : Changes σ τ t z :=
    ⟨hz.1,hz.2,hg.coherent.mpr (by simp [e])⟩
  apply h.collision
  constructor
  · intro i hi
    obtain ⟨z,hz,ho⟩ := guard.2.1 i hi
    exact ⟨z,move _ hz,ho⟩
  intro i hi j hj ne
  obtain ⟨z,hz,ho⟩ := guard.2.2 i hi j hj ne
  exact ⟨z,move _ hz,ho⟩

theorem basis (hg : Grouping σ τ W U rep) (guard : GuardForm σ τ W t) :
    F = 1 ∧ ∃ L : List Sig, L.length + U.length = σ.Fp.length ∧
      (∀ r ∈ L, BoolLinearForm r) ∧ (∀ z, (∀ r ∈ L, r z = false) → t z = false) ∧
      ∀ z, Shift σ z → (∀ r ∈ L, r z = false) → (∀ i ∈ U, z i = z (rep i)) →
        z = fun _ => false := by
  obtain ⟨B,hb,lin,ht,h0⟩ := guard.fewer h.linear h.fixed.nd h.many h.collision
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (show τ.Re ≠ [] from fun x => by
    have := h.five; simp [x] at this)
  let L := B ++ (τ.Re.erase u).map coord
  have hl : L.length = W.length + 3 := by
    unfold L
    rw [List.length_append,List.length_map,List.length_erase_of_mem hu,h.five]
    omega
  have line (r) (e : r ∈ L) : BoolLinearForm r := by
    rcases List.mem_append.mp e with e | e
    · exact lin r e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact coordinateEvaluation_boolLinear _
  have act (z) (e : ∀ l ∈ L, l z = false) : t z = false :=
    ht z (fun _ f => e _ (List.mem_append_left _ f))
  have det (z) (hz : Shift σ z) (e : ∀ l ∈ L, l z = false)
      (ex : ∀ i ∈ U, z i = z (rep i)) : z = fun _ => false := by
    have hc : Changes σ τ t z := ⟨hz,act z e,hg.coherent.mpr ex⟩
    have hw := h0 z hc (fun _ f => e _ (List.mem_append_left _ f))
    apply hg.determines hz hc.2.2 hw
    have other (i) (hi : i ∈ τ.Re) (ne : i ≠ u) : z i = false :=
      e _ (List.mem_append_right _ (List.mem_map_of_mem ((List.mem_erase_of_ne ne).mpr hi)))
    intro i hi
    by_cases ne : i = u
    · exact ne ▸ par_left h.relation.nd hu (h.last hc hw) other
    exact other i hi ne
  have rank := length_of_forms (inst11_of_inst37 h.inst)
    (L ++ U.map (fun i => xor11 i (rep i))) (by
      intro r e
      rcases List.mem_append.mp e with e | e
      · exact line r e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
      exact boolLinear_pair114 _ _) (fun z hz e => det z hz
        (fun _ f => e _ (List.mem_append_left _ f))
        (fun _ f => bxor_false145 (e _ (List.mem_append_right _ (List.mem_map_of_mem f)))))
  rw [List.length_append,List.length_map] at rank
  have hc := h.budget
  rw [drop,bill,h.price,h.four,phi11,h.inst.noAux] at hc
  have len := hg.perm.length_eq
  rw [List.length_append,List.length_append,h.five] at len
  have := (h.residual.small (Int.le_of_eq h.price)).2.2
  exact ⟨by omega,L,by omega,line,act,det⟩

theorem change_one (hg : Grouping σ τ W U rep) (guard : GuardForm σ τ W t)
    (hi : i ∈ U) :
    ∃ z, Shift σ z ∧ t z = false ∧ z i ≠ z (rep i) ∧
      ∀ j ∈ U, j ≠ i → z j = z (rep j) := by
  obtain ⟨_,L,hlen,lin,he,det⟩ := h.basis hg guard
  apply Classical.byContradiction
  intro no
  have rank := length_of_forms (inst11_of_inst37 h.inst)
    (L ++ (U.erase i).map (fun q => xor11 q (rep q))) (by
      intro r e
      rcases List.mem_append.mp e with e | e
      · exact lin r e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp e
      exact boolLinear_pair114 _ _) (by
        intro z hz e
        have hL (l) (hl : l ∈ L) := e l (List.mem_append_left _ hl)
        have eq (j) (hj : j ∈ U) (ne : j ≠ i) : z j = z (rep j) :=
          bxor_false145 (e _ (List.mem_append_right _
            (List.mem_map_of_mem ((List.mem_erase_of_ne ne).mpr hj))))
        apply det z hz hL
        intro j hj
        by_cases ne : j = i
        · subst j
          exact Classical.byContradiction fun e => no ⟨z,hz,he z hL,e,eq⟩
        exact eq j hj ne)
  rw [List.length_append,List.length_map,List.length_erase_of_mem hi] at rank
  have := List.length_pos_of_mem hi
  omega

theorem change (hg : Grouping σ τ W U rep) (guard : GuardForm σ τ W t) (w : Bits) :
    ∃ z, Shift σ z ∧ t z = false ∧ Coherent σ τ (xorDir z w) := by
  have assign (A : List Nat) (sub : A ⊆ U) :
      ∃ z, Shift σ z ∧ t z = false ∧ ∀ i ∈ A, xor (z i) (w i) = xor (z (rep i)) (w (rep i)) := by
    induction A with
    | nil => exact ⟨_,Shift.origin σ,h.linear.zero,by simp⟩
    | cons i A ih =>
      obtain ⟨z,hz,he,eq⟩ := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      by_cases good : xor (z i) (w i) = xor (z (rep i)) (w (rep i))
      · refine ⟨_,hz,he,fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact good
        exact eq j hj
      obtain ⟨v,hv,ht,ne,other⟩ := h.change_one hg guard (sub List.mem_cons_self)
      refine ⟨_,hz.add hv,by rw [h.linear.map_xor,he,ht];rfl,fun j hj => ?_⟩
      simp only [xorDir,Bool.xor_right_comm (z j) (v j) (w j),
        Bool.xor_right_comm (z (rep j)) (v (rep j)) (w (rep j))]
      by_cases ji : j = i
      · subst j
        simp [Bool.eq_not_of_ne ne,Bool.eq_not_of_ne good]
      rw [eq j ((List.mem_cons.mp hj).resolve_left ji),other j (sub hj) ji]
  obtain ⟨z,hz,he,eq⟩ := assign U (fun _ e => e)
  exact ⟨z,hz,he,hg.coherent.mpr eq⟩

end FiveSection
end KnuthNet
