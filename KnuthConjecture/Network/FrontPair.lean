import KnuthConjecture.Network.ReadOnce

set_option autoImplicit false

/-! # The first AND of a counterexample to A -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {g : Box} {G : Program}

/-- If both inputs to the first AND are primary and the second one
    occurs only once, blocking the first lets us fix the second for free. -/
theorem Fit.block_partner (h : Fit σ n) (hb : Basic n) (hp : 10 < phi11 σ)
    (hg : n.G = g :: G) (hc : g.conj = true)
    (ha : g.a ∈ n.X) (hd : g.b ∈ n.X) (hn : g.a ≠ g.b) (hu : n.d g.b = 1)
    (hx : Fixed σ.Dom (n.port g.a)) (hf : Fixed σ.Dom (n.port g.dst)) :
    ∃ m, Fit σ m ∧ m.price + 4 ≤ n.price := by
  have hU : g.b ∈ n.U := List.mem_append_left _ hd
  rw [n.degree hU, hg, refs, List.count_cons, List.count_cons] at hu
  simp only [beq_self_eq_true, ite_true] at hu
  have hr : g.b ∉ n.R.flatten := List.count_eq_zero.mp (by omega)
  have ht : g.b ∉ refs G n.o := List.count_eq_zero.mp (by omega)
  let v : Values := fun x k => if k = g.b then false else n.v x k
  let m := {n with v := v}
  have eq (k) (hk : k ≠ g.b) : wire v k = n.port k := by
    funext x; simp [v, wire, Net.port, hk]
  have out (k : Box) (hk : k ∈ n.G) : k.dst ≠ g.b :=
    fun e => h.run.chain.sep hU (mem_ids.mpr ⟨k, hk, e⟩)
  have hm : Fit σ m := by
    refine ⟨h.inst, ⟨h.run.lin, ?_, h.run.wide, h.run.chain, ?_, ?_⟩, ?_⟩
    · change Holds σ.Dom v n.R
      apply h.run.holds.congr
      intro i hi
      rw [eq i (fun e => hr (e ▸ hi))]
      exact Same.refl _ _
    · change Sound σ.Dom v n.G
      intro k hk
      unfold Box.ok
      rw [eq _ (out k hk)]
      rw [hg] at hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [hc, eq _ hn]
        exact ⟨false, false, hf.same (by
          refine ⟨false, fun x _ => ?_⟩
          simp [wire, v])⟩
      obtain ⟨u, w⟩ := box_refs hk n.o
      rw [eq _ (fun e => ht (e ▸ u)), eq _ (fun e => ht (e ▸ w))]
      exact h.run.sound k (by rw [hg]; exact List.mem_cons_of_mem _ hk)
    · change Same σ.Dom (target σ) (wire v n.o)
      rw [eq _ (fun e => ht (e ▸ answer_ref G n.o))]
      exact h.run.result
    intro k hk
    change Atom σ (wire v k)
    by_cases he : k = g.b
    · exact atom_iff.mpr (.inl ⟨false, fun x _ => by simp [wire, v, he]⟩)
    rw [eq k he]
    exact h.atoms k hk
  exact hm.two_fixed ⟨hb.normal, hb.used, hb.live⟩ hp ha hd hn (show Fixed σ.Dom (wire v g.a) by rwa [eq _ hn])
    ⟨false, fun x _ => by simp [Net.port, m, wire, v]⟩

theorem Violation.front_aux (h : Violation σ n a) (hg : n.G = g :: G) (hc : g.conj = true) :
    g.a ∈ n.Y ∨ g.b ∈ n.Y := by
  have ch := h.opt.run.chain
  rw [hg] at ch
  rcases List.mem_append.mp ch.1 with ha | ha
  · rcases List.mem_append.mp ch.2.1 with hb | hb
    · exfalso
      have hp := h.large
      have hv := h.bad
      have hm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
      have hn := h.opt.different (nonconstant h.inst (by omega)) g hm
      obtain ⟨_, hy⟩ := h.primary hb
      have hd : n.d g.b = 1 := by
        have h1 : 0 < n.d g.b := List.count_pos_iff.mpr (h.basic.used _ hb)
        apply Classical.byContradiction
        intro he
        exact Bool.false_ne_true ((hy.no_and h.below hp (by omega) g hm (.inr rfl)).symm.trans hc)
      obtain ⟨p, hx⟩ := h.primary ha
      have op : Op σ.Dom true (n.port g.a) (n.port g.b) (n.port g.dst) := by
        rw [← hc]; exact h.opt.run.sound g hm
      obtain ⟨u, w, hs⟩ := (show ∃ u w : Bool, Same σ.Dom (n.port g.dst)
        (fun x => (xor u (n.port g.a x)) && (xor w (n.port g.b x))) from op)
      obtain ⟨c, he⟩ := hx.same.phase
      let b := xor c u
      let τ := cut11 σ (input11 (a g.a)) p b
      have hl := coordinateEvaluation_boolLinear (a g.a)
      have sub : Sub σ τ := X11.netCutSub h.fit.inst hl hx.pivot hx.odd b
      have hcost : phi11 σ - phi11 τ = 4 := hx.cost_four h.below hp hv b
      have hfix (x) (hx' : τ.Dom x) : n.port g.a x = u := by
        obtain ⟨hz, hz'⟩ := (cut_dom11 h.fit.inst hl hx.pivot hx.odd b x).mp hx'
        simp [he x hz, coord, hz', b]
      have hfc : Fixed τ.Dom (n.port g.dst) := (hs.restrict sub.dom).fixed
        ⟨false, fun x hx' => by simp [hfix x hx']⟩
      obtain ⟨m, hm', hl'⟩ := (h.fit.sub sub).block_partner h.basic (by omega) hg hc ha hb hn hd
        ⟨u, hfix⟩ hfc
      have := h.below.large hm' (by omega) (Nat.le_of_eq (cut_dim11 _ hx.pivot b))
      omega
    exact .inr hb
  exact .inl ha

#print axioms Violation.front_aux

end KnuthNet
