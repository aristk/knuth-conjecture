import KnuthConjecture.Network.PairChoicePaid

set_option autoImplicit false

/-! # Assigning ordinary inputs with a prescribed phase -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {A X Y P U T Z Q B L W : List Nat} {S : Rows} {v w : Values} {c : Int}

/-- If a desired value is lost, the opposite cut saves at least one unit
even after the rank allowance. -/
theorem atom_choice (hi : Inst11 σ) (ha : Atom σ l) (x : Bits) (hx : σ.Dom x) :
    ∃ τ e, Toll σ τ (4 - (e : Nat)) ∧ Fixed τ.Dom l ∧ (e = 0 → τ.Dom x) := by
  rcases atom_iff.mp ha with fix | ⟨i,hm,hs⟩
  · exact ⟨σ,0,(Toll.refl hi).mono (by decide),fix,fun _ => hx⟩
  obtain ⟨p,hp,ho⟩ := hi.nonzero i hm
  have lin : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear _
  have sub (d) := X11.netCutSub hi lin hp ho d
  have fixed (d) : Fixed (cut11 σ (input11 i) p d).Dom l :=
    (hs.restrict (sub d).dom).fixed ⟨d,fun y hy => ((cut_dom11 hi lin hp ho d y).mp hy).2⟩
  by_cases hc : cost11 σ (input11 i) p (x i) ≤ 4
  · exact ⟨_,0,Toll.of_one (sub (x i)) (by rw [cut_drop hp];omega) (by simpa [bill,cost11] using hc)
      (by decide) (.one hi lin hp ho _),fixed _,fun _ => (cut_dom11 hi lin hp ho _ x).mpr ⟨hx,rfl⟩⟩
  have cheap : bill σ (cut11 σ (input11 i) p (!x i)) ≤ 2 := by
    have := cost_input11 hi hm hp ho (x i)
    have := cost_even11 σ (input11 i) p (x i)
    change cost11 _ _ _ _ ≤ 2
    split at * <;> omega
  exact ⟨_,1,⟨sub (!x i),by omega,by rw [cut_drop hp];omega,
    (X11.Trail.one hi lin hp ho (!x i)).weaken (by omega)⟩,fixed _,by simp⟩

/-- An assignment can be realized after detaching ports, as long as all
assigned inputs still have their original values. -/
def Plan (σ τ : State145) (v : Values) (A : List Nat) (c : Int) : Prop :=
  ∀ {X Y R P w}, Lin X Y R P → Holds σ.Dom w R →
    (∀ i ∈ A, i ∈ X) → (∀ i ∈ A, wire w i = wire v i) →
    ∃ T S Q, Step σ τ w X Y R P T Y S Q ((fees A (R.flatten ++ P) : Int) - c)

theorem plan_singles (hi : Inst11 σ) (ha : Atoms σ v A) (x : Bits) (hx : σ.Dom x) :
    ∃ τ e, Sub σ τ ∧ Plan σ τ v A ((if A.Nodup then 0 else 1) + (e : Nat)) ∧
      (∀ i ∈ A, Fixed τ.Dom (wire v i)) ∧ (e = 0 → τ.Dom x) := by
  induction A generalizing σ x with
  | nil =>
    refine ⟨σ,0,sub_refl hi,?_,by simp,fun _ => hx⟩
    intro X Y R P w h hv _ _
    exact ⟨_,_,_,(Step.refl h hv hi).mono (by simp [fees])⟩
  | cons i A ih =>
    have tail : Atoms σ v A := fun _ h => ha _ (List.mem_cons_of_mem _ h)
    by_cases hm : i ∈ A
    · obtain ⟨τ,e,hs,hp,hf,he⟩ := ih hi tail x hx
      refine ⟨τ,e,hs,?_,?_,he⟩
      · intro X Y R P w h hv hX hw
        obtain ⟨_,_,_,step⟩ := hp h hv (fun _ e => hX _ (List.mem_cons_of_mem _ e))
          (fun _ e => hw _ (List.mem_cons_of_mem _ e))
        have := fees_repeat (M := R.flatten ++ P) hm
        exact ⟨_,_,_,step.mono (by split <;> split <;> omega)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hf _ hm
      exact hf _ hj
    obtain ⟨τ,d,ht,fix,hd⟩ := atom_choice hi (ha i List.mem_cons_self) x hx
    obtain ⟨y,hy,eq⟩ : ∃ y, τ.Dom y ∧ (d = 0 → y = x) := by
      by_cases he : d = 0
      · exact ⟨x,hd he,fun _ => rfl⟩
      exact ⟨_,base τ,fun e => (he e).elim⟩
    obtain ⟨ρ,e,hs,hp,hf,he⟩ := ih ht.sub.inst (tail.sub ht.sub) y hy
    refine ⟨ρ,d+e,sub_trans ht.sub hs,?_,?_,fun h => eq (by omega) ▸ he (by omega)⟩
    · intro X Y R P w h hv hX hw
      rw [← hw i List.mem_cons_self] at fix
      obtain ⟨S,Q,h1,hn⟩ := h.fix_at hv (hX _ List.mem_cons_self) ht fix
      have ne (j) (hj : j ∈ A) : j ≠ i := fun e => hm (e ▸ hj)
      obtain ⟨_,_,_,h2⟩ := hp h1.move.lin h1.move.holds
        (fun j e => (List.mem_erase_of_ne (ne j e)).mpr (hX _ (List.mem_cons_of_mem _ e)))
        (fun _ e => hw _ (List.mem_cons_of_mem _ e))
      refine ⟨_,_,_,(h1.trans h2).mono ?_⟩
      rw [fees_head hm (fun j hj => hn j (ne j hj))]
      simp only [List.nodup_cons,hm,not_false_eq_true,true_and]
      split <;> split <;> omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fix.restrict hs.dom
    exact hf _ hj

#print axioms plan_singles

end KnuthNet
