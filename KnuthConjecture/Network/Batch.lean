import KnuthConjecture.Network.ColorRules
import KnuthConjecture.Network.TempPorts

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {v : Values} {σ : State145} {p q : Nat}

private theorem Lin.fix_keep (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hp : p ∈ X)
    (fp : Fixed σ.Dom (wire v p)) :
    ∃ S Q, Move σ.Dom v X Y R P (X.erase p) Y S Q ∧
      cost (X.erase p) Y S Q + 1 + (R.flatten ++ P).count p = cost X Y R P ∧
      Carried σ.Dom v X R S ∧ (Solvent Y R P → Solvent Y S Q) ∧
      ∀ j, j ≠ p → (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨hs, hc⟩ := h.fix_input hp
  refine ⟨_, _, ⟨hs, hv.fix fp, fun _ hi => List.mem_of_mem_erase hi, fun _ hi => hi,
    Routes.fix fp P⟩, hc, Carried.fix fp, ?_, ?_⟩
  · intro paid i hi
    have ne := h.sep hp hi
    rw [flat_filter_names,← List.filter_append,
      count_filter_keep (f := fun i => i != p) (i := i) (by simp [ne.symm])]
    exact paid _ hi
  intro j hj
  rw [flat_filter_names, ← List.filter_append,
    count_filter_keep (f := fun i => i != p) (i := j) (by simp [hj])]

#print axioms Lin.fix_keep

/-- Force agreement up to phase and preserve the occurrence count of every other input. -/
theorem Lin.price_pair_traced {τ : State145} (h : Lin X Y R P) (hv : Holds σ.Dom v R)
    (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q)
    (ht : (Toll σ τ 4 ∧ Same τ.Dom (wire v p) (wire v q)) ∨
      (Toll σ τ 7 ∧ Fixed τ.Dom (wire v p) ∧ Fixed τ.Dom (wire v q))) :
    ∃ T S Q, Step σ τ v X Y R P T Y S Q
      (3 + (if (R.flatten ++ P).count p = 0 then 1 else 0) +
        (if (R.flatten ++ P).count q = 0 then 1 else 0)) ∧
      Carried τ.Dom v X R S ∧ (Solvent Y R P → Solvent Y S Q) ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ j ∈ X, j ≠ p → j ≠ q → j ∈ T ∧ (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  rcases ht with ⟨ht, he⟩ | ⟨ht, fp, fq⟩
  · let f := fun i : Nat => if i = p then q else i
    have hf (i : Nat) : Same τ.Dom (wire v i) (wire v (f i)) := by
      by_cases e : i = p
      · subst i
        simpa [f] using he
      simpa [f, e] using Same.refl τ.Dom (wire v i)
    obtain ⟨hs, hc⟩ := h.join_inputs hp hq hne
    have hv' := hv.restrict ht.sub.dom
    refine ⟨_, _, _, ⟨⟨hs, hv'.rename (f := f) (fun i _ => (hf i).symm),
      fun _ hm => List.mem_of_mem_erase hm, fun _ hm => hm,
      Routes.map (f := f) (fun i _ => hf i)⟩, ht.mono ?_⟩, Carried.rename (f := f) hf, ?_, he, ?_⟩
    · split <;> split <;> omega
    · intro paid i hi
      rw [flat_map_names,← List.map_append,count_merge_ne (h.sep hq hi).symm (h.sep hp hi).symm]
      exact paid _ hi
    intro j hj hjp hjq
    refine ⟨(List.mem_erase_of_ne hjp).mpr hj, ?_⟩
    rw [flat_map_names, ← List.map_append]
    exact (count_merge_ne hjq hjp _).symm
  have hq' := (List.mem_erase_of_ne (Ne.symm hne)).mpr hq
  obtain ⟨S, Q, hm, hc, ha, pa, hk⟩ := h.fix_keep (hv.restrict ht.sub.dom) hp fp
  obtain ⟨J, L, hm', hc', ha', pa', hk'⟩ := hm.lin.fix_keep hm.holds hq' fq
  refine ⟨_, _, _, ⟨hm.trans hm', ht.mono ?_⟩,ha.trans ha' (fun _ e => e) hm.inputs,
    fun e => pa' (pa e),fp.same fq, ?_⟩
  · rw [← hk q (Ne.symm hne)] at hc'
    split <;> split <;> omega
  intro j hj hjp hjq
  exact ⟨(List.mem_erase_of_ne hjq).mpr ((List.mem_erase_of_ne hjp).mpr hj),
    (hk j hjp).trans (hk' j hjq)⟩

theorem Lin.price_pair_at {τ : State145} (h : Lin X Y R P) (hv : Holds σ.Dom v R)
    (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q)
    (ht : (Toll σ τ 4 ∧ Same τ.Dom (wire v p) (wire v q)) ∨
      (Toll σ τ 7 ∧ Fixed τ.Dom (wire v p) ∧ Fixed τ.Dom (wire v q))) :
    ∃ T S Q, Step σ τ v X Y R P T Y S Q
      (3 + (if (R.flatten ++ P).count p = 0 then 1 else 0) +
        (if (R.flatten ++ P).count q = 0 then 1 else 0)) ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ j ∈ X, j ≠ p → j ≠ q → j ∈ T ∧ (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨_,_,_,hs,_,_,he,hc⟩ := h.price_pair_traced hv hp hq hne ht
  exact ⟨_,_,_,hs,he,hc⟩

theorem Lin.price_pair (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ) (ha : Atoms σ v X)
    (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q) :
    ∃ τ T S Q, Step σ τ v X Y R P T Y S Q
      (3 + (if (R.flatten ++ P).count p = 0 then 1 else 0) +
        (if (R.flatten ++ P).count q = 0 then 1 else 0)) ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ j ∈ X, j ≠ p → j ≠ q → j ∈ T ∧ (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨τ, ht⟩ := pairToll hi (ha p hp) (ha q hq)
  exact ⟨_,h.price_pair_at hv hp hq hne ht⟩

#print axioms Lin.price_pair

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {A X Y P U T Z Q B L W : List Nat} {R S I J : Rows}
variable {σ τ ρ : State145} {v w : Values} {a b : Int} {n p i q : Nat}

/-- Assign an input while retaining the other names. -/
theorem Lin.fix_traced (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : i ∈ X)
    (ht : Toll σ τ a) (hf : Fixed τ.Dom (wire v i)) :
    ∃ S Q, Step σ τ v X Y R P (X.erase i) Y S Q (a - 1 - (R.flatten ++ P).count i) ∧
      Carried τ.Dom v X R S ∧ (Solvent Y R P → Solvent Y S Q) ∧
      ∀ j, j ≠ i → (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨S, Q, hm, hc, ha, pa, he⟩ := h.fix_keep (hv.restrict ht.sub.dom) hi hf
  exact ⟨_, _, ⟨hm, ht.mono (by omega)⟩, ha, pa, he⟩

theorem Lin.fix_at (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : i ∈ X)
    (ht : Toll σ τ a) (hf : Fixed τ.Dom (wire v i)) :
    ∃ S Q, Step σ τ v X Y R P (X.erase i) Y S Q (a - 1 - (R.flatten ++ P).count i) ∧
      ∀ j, j ≠ i → (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨_,_,hs,_,_,he⟩ := h.fix_traced hv hi ht hf
  exact ⟨_,_,hs,he⟩

#print axioms Lin.fix_at

/-- Assign the primary names on the temporary ports. A repeated name in
    the block saves at least one unit. Temporary primary ports have already
    been detached, so the baseline here is twice the number of positions. -/
theorem Lin.singles (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hx : ∀ i ∈ A, i ∈ X) :
    ∃ τ T S Q, Step σ τ v X Y R P T Y S Q
      ((fees A (R.flatten ++ P) : Int) - (if A.Nodup then 0 else 1)) ∧
      ∀ i ∈ A, Fixed τ.Dom (wire v i) := by
  induction A generalizing σ X R P with
  | nil => exact ⟨_, _, _, _, (Step.refl h hv hi).mono (by simp [fees]), by simp⟩
  | cons i A ih =>
    have hA : ∀ j ∈ A, j ∈ X := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    by_cases hm : i ∈ A
    · obtain ⟨τ, T, S, Q, hs, hf⟩ := ih h hv hi ha hA
      have := fees_repeat (M := R.flatten ++ P) hm
      refine ⟨_, _, _, _, hs.mono (by split <;> split <;> omega), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hf _ hm
      exact hf j hj
    have hu := hx i List.mem_cons_self
    obtain ⟨τ, ht, hf⟩ := atomToll hi (ha i hu)
    obtain ⟨S, Q, hs, he⟩ := h.fix_at hv hu ht hf
    have ne (j) (hj : j ∈ A) : j ≠ i := fun e => hm (e ▸ hj)
    have hx' (j) (hj : j ∈ A) : j ∈ X.erase i :=
      (List.mem_erase_of_ne (ne j hj)).mpr (hA j hj)
    obtain ⟨ρ, T, J, L, hm', hr⟩ := ih hs.move.lin hs.move.holds ht.sub.inst (hs.atoms ha) hx'
    refine ⟨_, _, _, _, (hs.trans hm').mono ?_, ?_⟩
    · rw [fees_head hm (fun j hj => he j (ne j hj))]
      simp only [List.nodup_cons, hm, not_false_eq_true, true_and]
      split <;> split <;> omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf.restrict hm'.sub.dom
    exact hr j hj

#print axioms Lin.singles

/-- Assign a pair before handling the rest of the block. The two
    positions pay for one fewer unit than the separate assignments. -/
theorem Lin.paired (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hx : ∀ i ∈ A, i ∈ X) (nd : A.Nodup) (hp : p ∈ A) (hq : q ∈ A)
    (hne : p ≠ q) :
    ∃ τ T S Q, Step σ τ v X Y R P T Y S Q ((fees A (R.flatten ++ P) : Int) - 1) ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ i ∈ A, i ≠ p → i ≠ q → Fixed τ.Dom (wire v i) := by
  let L := (A.erase p).erase q
  have perm : A.Perm (p :: q :: L) := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).mpr hq)).cons p)
  obtain ⟨np, nd'⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨nq, nl⟩ := List.nodup_cons.mp nd'
  obtain ⟨τ, T, S, Q, hs, he, hj⟩ := h.price_pair hv hi ha (hx p hp) (hx q hq) hne
  have keep (i) (hi : i ∈ L) : i ∈ T ∧ (R.flatten ++ P).count i = (S.flatten ++ Q).count i := by
    have hu := List.mem_cons_of_mem q hi
    exact hj i (hx i (perm.mem_iff.mpr (List.mem_cons_of_mem p hu)))
      (fun e => np (e ▸ hu)) (fun e => nq (e ▸ hi))
  obtain ⟨ρ, U, J, B, ht, hf⟩ := hs.move.lin.singles hs.move.holds hs.sub.inst (hs.atoms ha)
    (fun i hi => (keep i hi).1)
  refine ⟨_, _, _, _, (hs.trans ht).mono ?_, he.restrict ht.sub.dom, ?_⟩
  · rw [fees_perm perm, fees_head np (L := R.flatten ++ P) (fun _ _ => rfl),
      fees_head nq (fun i hi => (keep i hi).2), ite_eq_left nl]
    split <;> split <;> omega
  intro i hi hip hiq
  have hm := perm.mem_iff.mp hi
  simp only [List.mem_cons, hip, hiq, false_or] at hm
  exact hf i hm

#print axioms Lin.paired

end KnuthNet
