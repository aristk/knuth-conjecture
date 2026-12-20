import KnuthConjecture.Network.Independent

set_option autoImplicit false

/-! # Charging a blocking phase on a basis of reads -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j p : Nat} {b : Bool}

theorem Fit.change_values (h : Fit τ n) {e : Bits → Bits} (he : ∀ x, τ.Dom (e x))
    (ht : ∀ x, τ.Dom x → target τ x = target τ (e x))
    (hv : ∀ q ∈ n.X, Fixed τ.Dom (n.port q ∘ e) ∨ ∀ x, τ.Dom x → n.v (e x) q = n.v x q) :
    Fit τ {n with v := n.v ∘ e} := by
  refine ⟨h.inst, ⟨h.run.lin, ?_, h.run.wide, h.run.chain, ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨c, hc⟩ := h.run.holds r hr
    exact ⟨c, fun x _ => hc (e x) (he x)⟩
  · intro g hg
    exact (Op.pull (h.run.sound g hg) he).restrict (fun _ _ => trivial)
  · exact (Same.of_eq ht).trans ((h.run.result.pull he).restrict (fun _ _ => trivial))
  intro q hq
  apply atom_iff.mpr
  rcases hv q hq with hf | hv
  · exact .inl hf
  have hh : Same τ.Dom (n.port q ∘ e) (n.port q) := Same.of_eq hv
  rcases atom_iff.mp (h.atoms q hq) with hf | ⟨i, hi, hs⟩
  · exact .inl (hh.fixed hf)
  exact .inr ⟨i, hi, hh.trans hs⟩

/-- On the blocking face the hidden primary j can be set freely,
    because every assignment of the independent reads is realized. -/
theorem Blocks.freeze (h : Blocks σ n a i j b) (ha : Reads σ n a) (hs : Spans σ n a)
    (hd : n.X.length = σ.Fp.length) (hp : Primary σ n i (a i) p)
    (hj : j ∈ n.X) (hne : i ≠ j) :
    let τ := cut11 σ (input11 (a i)) p b
    ∃ m : Net, Fit τ m ∧ Basic m ∧ m.price = n.price ∧ m.X = n.X ∧
      (∀ k, m.d k = n.d k) ∧ Fixed τ.Dom (m.port i) ∧ Fixed τ.Dom (m.port j) ∧
      ∀ k ∈ n.X, k ≠ i → k ≠ j → Same τ.Dom (m.port k) (coord (a k)) := by
  intro τ
  have hc := inst11_of_inst37 hp.inst
  have hl := coordinateEvaluation_boolLinear (a i)
  have cut := cut_dom11 hc hl hp.pivot hp.odd b
  have sub : Sub σ τ := X11.netCutSub hc hl hp.pivot hp.odd b
  let val (x : Bits) (k) := if k = i then b else if k = j then false else x (a k)
  have hex (x) := hs.realize hd (val x)
  let e (x) := Classical.choose (hex x)
  have he (x) : σ.Dom (e x) ∧ ∀ k ∈ n.X, e x (a k) = val x k := Classical.choose_spec (hex x)
  have hi (x) : e x (a i) = b := by simp [(he x).2 i hp.input, val]
  have hev (x) : τ.Dom (e x) := (cut _).mpr ⟨(he x).1, hi x⟩
  have keep (k) (hk : k ∈ n.X) (hki : k ≠ i) (hkj : k ≠ j) (x) : e x (a k) = x (a k) := by
    simp [(he x).2 _ hk, val, hki, hkj]
  have ht (x) (hx : τ.Dom x) : target τ x = target τ (e x) := by
    rw [(restriction_of_sub hc sub x hx).2, (restriction_of_sub hc sub _ (hev x)).2]
    exact h _ (sub.dom _ hx) _ (he x).1 ((cut _).mp hx).2 (hi x)
      (fun k hk hki hkj => (keep _ hk hki hkj _).symm)
  have port (q) (hq : q ∈ n.X) : Same τ.Dom (n.port q ∘ e) (coord (a q) ∘ e) :=
    ((ha q hq).2.pull (fun x => (he x).1)).restrict (fun _ _ => trivial)
  have fi : Fixed τ.Dom (n.port i ∘ e) := (port _ hp.input).fixed ⟨b, fun x _ => hi x⟩
  have fj : Fixed τ.Dom (n.port j ∘ e) := (port _ hj).fixed
    ⟨false, fun x _ => by change e x (a j) = false; simp [(he x).2 _ hj, val, hne.symm]⟩
  have fit := (hp.opt.fit hc).sub sub
  refine ⟨_, fit.change_values hev ht ?_,
    ⟨hp.basic.normal, hp.basic.used, hp.basic.live⟩, rfl, rfl, fun _ => rfl, fi, fj, ?_⟩
  · intro k hk
    by_cases hki : k = i
    · exact .inl (hki.symm ▸ fi)
    by_cases hkj : k = j
    · exact .inl (hkj.symm ▸ fj)
    exact .inr fun x hx => (ha k hk).2.agree (he x).1 (sub.dom _ hx) (keep _ hk hki hkj _)
  intro k hk hki hkj
  exact (port k hk).trans (Same.of_eq (fun x _ => keep _ hk hki hkj x))

theorem Blocks.save (h : Blocks σ n a i j b) (ha : Reads σ n a) (hs : Spans σ n a)
    (hd : n.X.length = σ.Fp.length) (hp : Primary σ n i (a i) p)
    (hj : j ∈ n.X) (hne : i ≠ j)
    (hv : 10 < phi11 (cut11 σ (input11 (a i)) p b)) :
    ∃ m, Fit (cut11 σ (input11 (a i)) p b) m ∧ m.price + 4 ≤ n.price := by
  obtain ⟨t, ht, hb, he, hx, _, fi, fj, _⟩ := h.freeze ha hs hd hp hj hne
  rw [← he]
  exact ht.two_fixed hb hv (hx.symm ▸ hp.input) (hx.symm ▸ hj) hne fi fj

#print axioms Blocks.save

end KnuthNet
