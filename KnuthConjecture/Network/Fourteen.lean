import KnuthConjecture.Network.BlockedFace
import KnuthConjecture.Network.SignSum

set_option autoImplicit false

/-! # The exceptional case of assertion A -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- Two blocked reads force the exceptional five-sign relation. -/
theorem exceptional_of_blocked (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 14)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (hv : n.price ≤ 7) (hs : Spans σ n a) : Exceptional σ := by
  have hc := inst11_of_inst37 hi
  have := phi_le hc
  have := hs.length
  have := ho.run.surplus hb
  have hd : n.X.length = σ.Fp.length := by omega
  have hr : σ.Fp.length = 4 := by omega
  have hl : σ.Re.length = 5 := by rw [phi11, hi.noAux] at hp; omega
  have hk : σ.Re.length + 3 = 2 * σ.Fp.length := by omega
  obtain ⟨i, hi', j, hj, hne, ⟨b, hf⟩, ⟨d, hg⟩⟩ := hs.blocked_pair hi ha ho hb hd
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p, h⟩ := ha.primary hi ho hb hi'
  obtain ⟨q, k⟩ := ha.primary hi ho hb hj
  have ix := h.isolated_fourteen ih hp hv
  have iy := k.isolated_fourteen ih hp hv
  have hx := hf.rejects ha h ix hj hne hd hk (by omega)
  have hy := hg.rejects ha k iy hi' hne.symm hd hk (by omega)
  obtain ⟨_, zx, hzx, ezx, fx⟩ := rejecting_flip hi (by omega) h.real ix h.pivot h.odd hx
  obtain ⟨_, zy, hzy, ezy, fy⟩ := rejecting_flip hi (by omega) k.real iy k.pivot k.odd hy
  have hn : a i ≠ a j := fun e => hne (ha.injective ho (nonconstant hi (by omega)) hi' hj e)
  have ht := free_of_one_fixed ix hzx fx
  have rel := five_relation hi ht hr hl h.real k.real hn (by
    rintro u (rfl | rfl)
    · exact ⟨zx, hzx, ezx, fx⟩
    exact ⟨zy, hzy, ezy, fy⟩)
  refine ⟨hr, hl, rel.zero, ?_⟩
  intro x hsx hax y hsy hay
  exact five_unique hi hl rel h.real k.real hn (fun _ hu hu' =>
    ⟨forced_sign hi (by omega) h.real ix h.pivot h.odd hx hu hu',
      forced_sign hi (by omega) k.real iy k.pivot k.odd hy hu hu'⟩) hsx hax hsy hay

theorem lower_fourteen (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 14) :
    Lower σ := by
  intro n hn
  by_cases hv : phi11 σ ≤ (n.price : Int) + 6
  · exact .inl hv
  obtain ⟨m, _, ho, hb, ha, hs, hl, _⟩ := hn.deficit_rank hi ih (by omega) (by omega)
  have := phi_le hn.inst
  have := hs.length
  have := ho.run.surplus hb
  exact .inr ⟨exceptional_of_blocked hi ih hp ho hb ha (by omega) hs, by omega⟩

/-- All rank-induction steps below the first equality case of P. -/
theorem lower_below_sixteen (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ < 16) :
    Lower σ := by
  by_cases hs : phi11 σ < 10
  · exact lower_small hi hs
  have := phi_even11 σ
  by_cases h : phi11 σ = 10
  · exact lower_ten hi ih h
  by_cases h' : phi11 σ = 12
  · exact lower_twelve hi ih h'
  exact lower_fourteen hi ih (by omega)

#print axioms exceptional_of_blocked
#print axioms lower_below_sixteen

end KnuthNet
