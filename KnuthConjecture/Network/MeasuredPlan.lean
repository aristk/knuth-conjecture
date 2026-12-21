import KnuthConjecture.Network.ProtectedLift

set_option autoImplicit false

/-! # Choosing the initial phases while protecting unaffected readings -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

variable {c : Int}

theorem choose_atom (hi : Inst11 σ) (ha : Atom σ l) (x : Bits) (hx : σ.Dom x) :
    ∃ τ e, Toll σ τ (4 - (e : Nat)) ∧ Fixed τ.Dom l ∧ (e = 0 → τ.Dom x) ∧
      (Fixed σ.Dom l → σ = τ) := by
  by_cases hf : Fixed σ.Dom l
  · exact ⟨σ,0,(Toll.refl hi).mono (by decide),hf,fun _ => hx,fun _ => rfl⟩
  obtain ⟨τ,e,ht,hg,he⟩ := atom_choice hi ha x hx
  exact ⟨_,_,ht,hg,he,fun h => (hf h).elim⟩

def MeasuredPlan (σ τ : State145) (v : Values) (A : List Nat) (c : Int) (d : Nat) : Prop :=
  ∀ {X Y R P w}, Lin X Y R P → Holds σ.Dom w R → Atoms σ w X →
    (∀ i ∈ A, i ∈ X) → (∀ i ∈ A, wire w i = wire v i) →
    ∃ T S Q, Measured σ τ w X Y R P T Y S Q ((fees A (R.flatten ++ P) : Int) - c) d

theorem choose_singles (hi : Inst11 σ) (ha : Atoms σ v A) (x : Bits) (hx : σ.Dom x) :
    ∃ τ e, Sub σ τ ∧ MeasuredPlan σ τ v A ((if A.Nodup then 0 else 1) + (e : Nat)) 0 ∧
      (∀ i ∈ A, Fixed τ.Dom (wire v i)) ∧ (e = 0 → τ.Dom x) := by
  induction A generalizing σ x with
  | nil =>
    refine ⟨σ,0,sub_refl hi,?_,by simp,fun _ => hx⟩
    intro X Y R P w h hv _ _ _
    exact ⟨_,_,_,(Measured.refl (d := 0) h hv hi).mono (by simp [fees]) (by simp)⟩
  | cons i A ih =>
    have tail : Atoms σ v A := fun _ h => ha _ (List.mem_cons_of_mem _ h)
    by_cases hm : i ∈ A
    · obtain ⟨τ,e,hs,hp,hf,he⟩ := ih hi tail x hx
      refine ⟨τ,e,hs,?_,?_,he⟩
      · intro X Y R P w h hv hA hX hw
        obtain ⟨_,_,_,step⟩ := hp h hv hA (fun _ e => hX _ (List.mem_cons_of_mem _ e))
          (fun _ e => hw _ (List.mem_cons_of_mem _ e))
        have := fees_repeat (M := R.flatten ++ P) hm
        exact ⟨_,_,_,step.mono (by split <;> split <;> omega) (by simp)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hf _ hm
      exact hf _ hj
    obtain ⟨τ,d,ht,fix,hd,hr⟩ := choose_atom hi (ha i List.mem_cons_self) x hx
    obtain ⟨y,hy,eq⟩ : ∃ y, τ.Dom y ∧ (d = 0 → y = x) := by
      by_cases he : d = 0
      · exact ⟨x,hd he,fun _ => rfl⟩
      exact ⟨_,base τ,fun e => (he e).elim⟩
    obtain ⟨ρ,e,hs,hp,hf,he⟩ := ih ht.sub.inst (tail.sub ht.sub) y hy
    refine ⟨ρ,d+e,sub_trans ht.sub hs,?_,?_,fun h => eq (by omega) ▸ he (by omega)⟩
    · intro X Y R P w h hv hA hX hw
      rw [← hw i List.mem_cons_self] at fix hr
      obtain ⟨S,Q,h1,hn⟩ := h.measured_fix hv hi (hA _ (hX _ List.mem_cons_self))
        (hX _ List.mem_cons_self) ht (by omega) fix hr
      have ne (j) (hj : j ∈ A) : j ≠ i := fun e => hm (e ▸ hj)
      obtain ⟨_,_,_,h2⟩ := hp h1.move.lin h1.move.holds (h1.toStep.atoms hA)
        (fun j e => (List.mem_erase_of_ne (ne j e)).mpr (hX _ (List.mem_cons_of_mem _ e)))
        (fun _ e => hw _ (List.mem_cons_of_mem _ e))
      refine ⟨_,_,_,(h1.trans h2 (.inl rfl)).mono ?_ (by simp)⟩
      rw [fees_head hm (fun j hj => hn j (ne j hj))]
      simp only [List.nodup_cons,hm,not_false_eq_true,true_and]
      split <;> split <;> omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fix.restrict hs.dom
    exact hf _ hj

theorem choose_pair (hi : Inst11 σ) (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) (nd : A.Nodup)
    (rate : PairRate σ τ v p q) (refl : Same σ.Dom (wire v p) (wire v q) → σ = τ)
    (tail : MeasuredPlan τ ρ v ((A.erase p).erase q) c 0) :
    MeasuredPlan σ ρ v A (1+c) 1 := by
  intro X Y R P w h hv ha hx hw
  let L := (A.erase p).erase q
  have perm : A.Perm (p :: q :: L) := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hq)).cons p)
  obtain ⟨np, nd'⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨nq, nl⟩ := List.nodup_cons.mp nd'
  have sub (j) (hj : j ∈ L) := perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  obtain ⟨T,S,Q,hs,_,hj⟩ := h.measured_pair hv hi ha (hx _ hp) (hx _ hq) ne
    (by rw [hw _ hp,hw _ hq];exact rate) (by rw [hw _ hp,hw _ hq];exact refl)
  have keep (i) (hi : i ∈ L) : i ∈ T ∧ (R.flatten ++ P).count i = (S.flatten ++ Q).count i :=
    hj i (hx _ (sub i hi)) (fun e => np (List.mem_cons_of_mem _ (e ▸ hi))) (fun e => nq (e ▸ hi))
  obtain ⟨_,_,_,ht⟩ := tail hs.move.lin hs.move.holds (hs.toStep.atoms ha) (fun i hi => (keep i hi).1)
    (fun _ e => hw _ (sub _ e))
  refine ⟨_,_,_,(hs.trans ht (.inr (.inl rfl))).mono ?_ (by simp)⟩
  rw [fees_perm perm, fees_head np (L := R.flatten ++ P) (fun _ _ => rfl),
    fees_head nq (fun i hi => (keep i hi).2)]
  unfold L
  split <;> split <;> omega

end KnuthNet
