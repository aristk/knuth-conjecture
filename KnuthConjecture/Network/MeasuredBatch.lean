import KnuthConjecture.Network.MeasuredInputs

set_option autoImplicit false

/-! # Exceptional classes for blocks of primary requests -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem Lin.measured_singles (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hx : ∀ i ∈ A, i ∈ X) :
    ∃ τ T S Q, Measured σ τ v X Y R P T Y S Q
      ((fees A (R.flatten ++ P) : Int) - (if A.Nodup then 0 else 1)) 0 ∧
      ∀ i ∈ A, Fixed τ.Dom (wire v i) := by
  induction A generalizing σ X R P with
  | nil => exact ⟨_, _, _, _, (Measured.refl (d := 0) h hv hi).mono (by simp [fees]) (by simp), by simp⟩
  | cons i A ih =>
    have hA : ∀ j ∈ A, j ∈ X := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    by_cases hm : i ∈ A
    · obtain ⟨τ, T, S, Q, hs, hf⟩ := ih h hv hi ha hA
      have := fees_repeat (M := R.flatten ++ P) hm
      refine ⟨_, _, _, _, hs.mono (by split <;> split <;> omega) (by simp), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hf _ hm
      exact hf j hj
    have hu := hx i List.mem_cons_self
    obtain ⟨τ, ht, hf, hr⟩ := single_request hi (ha i hu)
    obtain ⟨S, Q, hs, he⟩ := h.measured_fix hv hi (ha i hu) hu ht (by omega) hf hr
    have ne (j) (hj : j ∈ A) : j ≠ i := fun e => hm (e ▸ hj)
    have hx' (j) (hj : j ∈ A) : j ∈ X.erase i :=
      (List.mem_erase_of_ne (ne j hj)).mpr (hA j hj)
    obtain ⟨ρ, T, J, L, hm', hr⟩ := ih hs.move.lin hs.move.holds ht.sub.inst (hs.toStep.atoms ha) hx'
    refine ⟨_, _, _, _, (hs.trans hm' (.inr (.inl rfl))).mono ?_ (by simp), ?_⟩
    · rw [fees_head hm (fun j hj => he j (ne j hj))]
      simp only [List.nodup_cons, hm, not_false_eq_true, true_and]
      split <;> split <;> omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf.restrict hm'.sub.dom
    exact hr j hj

/-- Assign a pair before handling the rest of the block. The two
    positions pay for one fewer unit than the separate assignments. -/
theorem Lin.measured_paired (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hx : ∀ i ∈ A, i ∈ X) (nd : A.Nodup) (hp : p ∈ A) (hq : q ∈ A)
    (hne : p ≠ q) :
    ∃ τ T S Q, Measured σ τ v X Y R P T Y S Q ((fees A (R.flatten ++ P) : Int) - 1) 1 ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ i ∈ A, i ≠ p → i ≠ q → Fixed τ.Dom (wire v i) := by
  let L := (A.erase p).erase q
  have perm : A.Perm (p :: q :: L) := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).mpr hq)).cons p)
  obtain ⟨np, nd'⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨nq, nl⟩ := List.nodup_cons.mp nd'
  obtain ⟨τ, choice, hr⟩ := pair_request hi (ha p (hx p hp)) (ha q (hx q hq))
  obtain ⟨T, S, Q, hs, he, hj⟩ := h.measured_pair hv hi ha (hx p hp) (hx q hq) hne choice hr
  have keep (i) (hi : i ∈ L) : i ∈ T ∧ (R.flatten ++ P).count i = (S.flatten ++ Q).count i := by
    have hu := List.mem_cons_of_mem q hi
    exact hj i (hx i (perm.mem_iff.mpr (List.mem_cons_of_mem p hu)))
      (fun e => np (e ▸ hu)) (fun e => nq (e ▸ hi))
  obtain ⟨ρ, U, J, B, ht, hf⟩ := hs.move.lin.measured_singles hs.move.holds hs.sub.inst (hs.toStep.atoms ha)
    (fun i hi => (keep i hi).1)
  refine ⟨_, _, _, _, (hs.trans ht (.inr (.inl rfl))).mono ?_ (by simp), he.restrict ht.sub.dom, ?_⟩
  · rw [fees_perm perm, fees_head np (L := R.flatten ++ P) (fun _ _ => rfl),
      fees_head nq (fun i hi => (keep i hi).2), ite_eq_left nl]
    split <;> split <;> omega
  intro i hi hip hiq
  have hm := perm.mem_iff.mp hi
  simp only [List.mem_cons, hip, hiq, false_or] at hm
  exact hf i hm

end KnuthNet
