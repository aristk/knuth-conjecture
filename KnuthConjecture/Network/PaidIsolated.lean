import KnuthConjecture.Network.PaidZero

set_option autoImplicit false

/-! # Every ordinary input of a paid counterexample is isolated -/

namespace KnuthNet.Extra

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q i j p : Nat} {l : Sig}
    (h : Extra σ n a q l)
include h

theorem two_fixed (hs : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hc : bill σ τ ≤ 4) (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j)
    (fi : Fixed τ.Dom (n.port i)) (fj : Fixed τ.Dom (n.port j)) : False := by
  have hp := h.big
  unfold bill at hc
  have ht := h.grant.sub hs
  obtain ⟨m,hr,hx,hv,fee⟩ := ht.run.remove_inputs h.basic (varies_large hs.inst (by omega))
    (M := [i,j]) (by simp [hi,hj]) (by simp [ne]) (by simp [fi,fj])
  have he := h.limit (ht.keep hr (hx.symm ▸ List.filter_sublist.subset)
    (by intro t _; rw [Net.port,hv]; rfl)) (by omega) hd
  have di : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used _ hi)
  have dj : 0 < n.d j := List.count_pos_iff.mpr (h.basic.used _ hj)
  simp at fee
  unfold bill at he
  omega

theorem no_zero (hi : i ∈ n.X.erase q) (hp : p ∈ σ.Fp) (ho : σ.dir p (a i) = true) (b) :
    let τ := cut11 σ (input11 (a i)) p b
    ∀ j ∈ τ.S, j ∈ τ.Re := by
  intro τ j hj
  apply Classical.byContradiction
  intro hr
  have hs : Sub σ τ := X11.netCutSub h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b
  have hv := h.big
  have ha := h.bad
  have hc : phi11 σ - phi11 τ = 4 := h.four hi hp ho b
  have hd : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have fi : Fixed τ.Dom (n.port i) := ((h.reads _ hi).2.restrict hs.dom).fixed
    ⟨b,fun x hx => ((cut_dom11 h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b x).mp hx).2⟩
  have im := List.mem_of_mem_erase hi
  have ht := h.grant.sub hs
  obtain ⟨m,_,pr,hx,fee⟩ := ht.run.fix_input h.basic (varies_large hs.inst (by omega)) im fi
  have sep : Separates τ.Dom m := by
    intro x h1 y h2 he
    apply h.separates _ (hs.dom _ h1) _ (hs.dom _ h2)
    intro k hk
    by_cases ne : k = i
    · exact ne.symm ▸ fi.eq h1 h2
    rw [hx,pr.val] at he
    exact he _ ((List.mem_erase_of_ne ne).mpr hk)
  have := (h.degree hi).1
  obtain ⟨k,hk,hk',_⟩ := h.zero (ht.rebuilt pr) sep (by omega) (by omega) (by omega) hj hr
  rw [hx] at hk
  rw [Net.port,pr.val] at hk'
  obtain ⟨ne,hm⟩ := h.opt.run.lin.inputs.mem_erase_iff.mp hk
  obtain ⟨ρ,hu,_,hu',hu'',fj⟩ := zero_section hs.inst (hs.inst.accepts (by omega)) (by omega) hj hr
  exact h.two_fixed (sub_trans hs hu) (by omega) (by unfold bill; omega) im hm ne.symm
    (fi.restrict hu.dom) ((hk'.restrict hu.dom).fixed fj)

theorem isolated (hi : i ∈ n.X.erase q) : Isolated σ (a i) := by
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.primary hi)
  intro j hj k hk
  apply Classical.byContradiction
  intro hn
  obtain ⟨hne,hz,hc⟩ := triangle_collision h.inst (h.reads i hi).1 hp ho hj hk
    (fun t ht => Classical.byContradiction fun he => hn ⟨t,ht,he⟩)
  obtain ⟨b,hm,hr,_⟩ := cancelling_phase h.inst hp hj hk hne hz hc
  exact hr (h.no_zero hi hp ho b _ hm)

#print axioms isolated

end KnuthNet.Extra
