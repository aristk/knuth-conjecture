import KnuthConjecture.Network.DropPartner

set_option autoImplicit false

/-! # The all-private case of A for Q ≥ 20 (Chapter 6, §5) -/

namespace KnuthNet.Violation
open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {g : Box} {G : Program} {q e : Nat}

theorem block_private (h : Violation σ n a) (safe : q ∈ n.Y → SafeCut σ (n.port q))
    (once : ∀ i ∈ n.X, n.d i = 1) (hg : n.G = g :: G) (hc : g.conj = true)
    (he : e ∈ n.Y) (hop : (g.a = q ∧ g.b = e) ∨ (g.b = q ∧ g.a = e)) : False := by
  have hp := h.large
  have hv := h.bad
  have gm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
  have hq : g.a = q ∨ g.b = q := hop.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have he' : g.a = e ∨ g.b = e := hop.elim (fun h => .inr h.2) (fun h => .inl h.2)
  have nd := h.opt.different (nonconstant h.inst (by omega)) g gm
  have hne : q ≠ e := by
    rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> subst q <;> subst e <;> first | exact nd | exact nd.symm
  have low : n.d e ≤ 2 := by
    apply Nat.le_of_not_gt
    intro hd
    have := (h.front_private (h.safe_branch once he hd) once hg hc he he').1
    omega
  obtain ⟨heR, heP⟩ := h.basic.normal.private he
    (List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem he)) low
  have ch := h.opt.run.chain
  rw [hg] at ch
  have hqU : q ∈ n.U := hq.elim (fun h => h ▸ ch.1) (fun h => h ▸ ch.2.1)
  rcases List.mem_append.mp hqU with hx | hy
  · have port : q ∈ n.P := mem_ports.mpr ⟨hq.elim
      (fun e => e ▸ (box_refs gm n.o).1) (fun e => e ▸ (box_refs gm n.o).2), hqU⟩
    obtain ⟨p, prim⟩ := h.primary hx
    have op := h.opt.run.sound g gm
    unfold Box.ok at op
    rw [hc] at op
    obtain ⟨u, w, hw⟩ := (show ∃ u w : Bool, Same σ.Dom (n.port g.dst)
      (fun x => (xor u (n.port g.a x)) && (xor w (n.port g.b x))) from op)
    obtain ⟨c, hphase⟩ := prim.same.phase
    let d := if g.a = q then u else w
    let b := xor c d
    let τ := cut11 σ (input11 (a q)) p b
    have hl := coordinateEvaluation_boolLinear (a q)
    have sub : Sub σ τ := X11.netCutSub h.fit.inst hl prim.pivot prim.odd b
    have cost : phi11 σ - phi11 τ = 4 := prim.cost_four h.below h.large hv b
    have fix (x) (hx : τ.Dom x) : n.port q x = d := by
      obtain ⟨hz, hz'⟩ := (cut_dom11 h.fit.inst hl prim.pivot prim.odd b x).mp hx
      simp [hphase x hz, coord, hz', b]
    have fd : Fixed τ.Dom (n.port g.dst) := by
      apply (hw.restrict sub.dom).fixed
      refine ⟨false, fun x hx => ?_⟩
      by_cases eq : g.a = q
      · simp [eq, fix x hx, d]
      simp [hq.resolve_left eq, fix x hx, d, eq]
    have fit := h.fit.sub sub
    obtain ⟨m, hm, hs⟩ := fit.ready_block h.basic (by omega) hg he heP hop ⟨d, fix⟩ fd
      (fit.ready_input h.basic hx (once _ hx) port he heR heP)
    have := h.below.large hm (by omega) (Nat.le_of_eq (cut_dim11 _ prim.pivot b))
    omega
  obtain ⟨_, hqR, _, I, J, r, hr, his, ha, _, hh⟩ := h.front_private (safe hy) once hg hc hy hq
  obtain ⟨τ, sub, _, fix, cost, bound, hor⟩ :=
    front_section h.inst h.opt h.basic hp h.below (safe hy) hg hc hy hq
  have fit := h.fit.sub sub
  rcases hor with ⟨fd, _⟩ | cheap
  · obtain ⟨m, hm, hs⟩ := fit.ready_block h.basic (by omega) hg he heP hop fix fd
      (fit.ready_pivot h.basic hy hqR fix he heR heP hne hr his ha)
    have := bound m hm
    omega
  obtain ⟨m, f, hm, hs⟩ := fit.run.pivot h.basic (varies_large sub.inst (by omega)) hy fix hr his ha
  have := bound m (fit.rebuilt hm)
  omega

theorem repeated (h : Violation σ n a)
    (hg : n.G = g :: G) (hc : g.conj = true) : ∃ i ∈ n.X, 2 ≤ n.d i := by
  apply Classical.byContradiction
  intro hn
  have once (i) (hi : i ∈ n.X) : n.d i = 1 := by
    have : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used i hi)
    have : ¬2 ≤ n.d i := fun e => hn ⟨i, hi, e⟩
    omega
  by_cases ha : g.a ∈ n.Y
  · by_cases hb : g.b ∈ n.Y
    · have safe : SafeCut σ (n.port g.a) ∨ SafeCut σ (n.port g.b) := by
        by_cases hp : 22 ≤ phi11 σ
        · exact .inl (.inl hp)
        obtain ⟨hf, hm, _⟩ := h.five once hp
        by_cases he : Same σ.Dom (n.port g.a) (parityOver σ.Re)
        · have ht := nonconstant h.inst (by have := h.large; omega)
          have gm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
          exact .inr (.inr ⟨hf, hm, fun hh => h.opt.operands ht g gm (he.trans hh.symm)⟩)
        exact .inl (.inr ⟨hf, hm, he⟩)
      rcases safe with hsa | hsb
      · exact h.block_private (fun _ => hsa) once hg hc hb (.inl ⟨rfl, rfl⟩)
      exact h.block_private (fun _ => hsb) once hg hc ha (.inr ⟨rfl, rfl⟩)
    exact h.block_private (q := g.b) (fun h => (hb h).elim) once hg hc ha (.inr ⟨rfl, rfl⟩)
  have hb := (h.front_aux hg hc).resolve_left ha
  exact h.block_private (q := g.a) (fun h => (ha h).elim) once hg hc hb (.inl ⟨rfl, rfl⟩)

#print axioms repeated

end KnuthNet.Violation
