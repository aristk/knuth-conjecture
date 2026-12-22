import KnuthConjecture.Network.FrontPair

set_option autoImplicit false

/-! # Removing a constant gate anywhere in the ordinary program -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o r i : Nat} {v : Values} {D : Domain}
  {f : Wiring} {g : Box}

theorem mem_ids_rewrite (hi : i ∈ ids (rewrite f G)) : i ∈ ids G := by
  obtain ⟨b, hb, rfl⟩ := mem_ids.mp hi
  obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hb
  refine mem_ids.mpr ⟨a, ha, ?_⟩
  unfold Box.image at he
  split at he <;> cases he
  rfl

/-- A fixed gate vanishes, and at least one of its readers vanishes as
    well. Every operand used only here becomes unused. If the operand
    came from an earlier gate, that earlier gate is still present. -/
theorem Chain.drop_lone (h : Chain U G o) (hs : Sound D v G) (hl : Live G o)
    (ho : ¬Fixed D (wire v o)) (hg : g ∈ G) (hf : Fixed D (wire v g.dst)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧
      H.length + 2 ≤ G.length ∧ ∀ i, (i = g.a ∨ i = g.b) → (refs G o).count i ≤ 1 →
        i ∉ refs H r ∧ (i ∈ ids G → i ∈ ids H) := by
  induction G generalizing U with
  | nil => contradiction
  | cons b G ih =>
    rcases List.mem_cons.mp hg with e | hg
    · subst b
      let V := ports U G o
      have hh := h.2.2.2
      have sub (j) (hj : j ∈ V) := List.mem_cons_of_mem g.dst (mem_ports.mp hj).2
      have keep (j) (hj : j ∈ (ports (g.dst :: U) G o).filter (fun i => i != g.dst)) :
          j ∈ V := by
        obtain ⟨hm, he⟩ := List.mem_filter.mp hj
        have hp := mem_ports.mp hm
        exact mem_ports.mpr ⟨hp.1, (List.mem_cons.mp hp.2).resolve_left (by simpa using he)⟩
      obtain ⟨f, r, ht⟩ := hh.trace hs.tail ho (Routes.fix hf _) keep
        (fun _ hi => hh.sep (sub _ hi))
      have hc : Chain U (rewrite f G) r := ht.chain.change
        (fun _ _ hi => (mem_ports.mp hi).2)
        (fun _ hi hj => hh.sep (List.mem_cons_of_mem _ hi) (mem_ids_rewrite hj))
      have hk := hh.fee (hl.tail h) ht.action (by rw [ht.output]; simp)
      rw [ht.input] at hk
      have hlen : ((ports (g.dst :: U) G o).filter (fun i => i != g.dst)).length <
          (ports (g.dst :: U) G o).length := by
        apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        intro he
        have := List.length_filter_eq_length_iff.mp he g.dst
          (mem_ports.mpr ⟨hl.first h, List.mem_cons_self⟩)
        simp at this
      refine ⟨_, _, hc, ht.sound, ht.result, by rw [List.length_cons]; omega, ?_⟩
      intro i hi hu
      have hi' : i ∈ U := hi.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.1)
      refine ⟨?_, fun hem => (h.sep hi' hem).elim⟩
      intro hm
      have hj := (List.mem_append.mp (ht.chain.cover _ hm)).resolve_right (hc.sep hi')
      have := List.count_pos_iff.mpr (mem_ports.mp hj).1
      rw [refs, List.count_cons, List.count_cons] at hu
      rcases hi with rfl | rfl <;> simp only [beq_self_eq_true, ite_true] at hu <;> omega
    obtain ⟨H, r, hc, hsound, he, hlen, hu⟩ := ih h.2.2.2 hs.tail (hl.tail h) hg
    refine ⟨b :: H, r, ⟨h.1, h.2.1, h.2.2.1, hc⟩, ?_, he, by simp only [List.length_cons]; omega, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.head
      exact hsound _ ha
    intro i hi hd
    have hr : i ∈ refs G o := hi.elim
      (fun e => e.symm ▸ (box_refs hg o).1) (fun e => e.symm ▸ (box_refs hg o).2)
    have := List.count_pos_iff.mpr hr
    rw [refs, List.count_cons, List.count_cons] at hd
    obtain ⟨hv, hid⟩ := hu i hi (by omega)
    constructor
    · simp only [refs, List.mem_cons, hv, or_false]
      rintro (rfl | rfl) <;> simp only [beq_self_eq_true, ite_true] at hd <;> omega
    exact fun hm => List.mem_cons.mpr ((List.mem_cons.mp hm).imp_right hid)

#print axioms Chain.drop_lone

variable {σ : State145} {n : Net} {x y k p : Nat} {a : Nat → Nat}

open KnuthChart

/-- In a section on which a gate becomes constant, remove both the
    gate and the name x that no longer has other uses. -/
theorem Fit.remove_lone (h : Fit σ n) (hl : Live n.G n.o)
    (ht : ¬Fixed σ.Dom (target σ)) (hg : g ∈ n.G) (hf : Fixed σ.Dom (n.port g.dst))
    (hx : x ∈ n.X) (hd : n.d x = 1) (he : x = g.a ∨ x = g.b) :
    ∃ m, Fit σ m ∧ m.price + 3 ≤ n.price ∧ m.X = n.X.erase x ∧ m.R = n.R ∧
      ∀ j, (j = g.a ∨ j = g.b) → (refs n.G n.o).count j ≤ 1 →
        j ∉ refs m.G m.o ∧ (j ∈ ids n.G → j ∈ ids m.G) := by
  obtain ⟨H, r, hc, hs, ho, hlen, hu⟩ := h.run.chain.drop_lone h.run.sound hl
    (fun e => ht (h.run.result.fixed e)) hg hf
  let m := {n with X := n.X.erase x, G := H, o := r}
  rw [n.degree (List.mem_append_left _ hx)] at hd
  have hr := List.count_pos_iff.mpr (he.elim
    (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2) :
      x ∈ refs n.G n.o)
  have he' : x ∉ refs H r := (hu x he (by omega)).1
  have hn : x ∉ n.R.flatten := List.count_eq_zero.mp (by omega)
  have hu' : n.U.Perm (x :: m.U) := (List.perm_cons_erase hx).append_right n.Y
  have hh : Chain m.U H r := hc.narrow (List.erase_sublist.append_right _) (by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_ports.mp hj
    exact (List.mem_cons.mp (hu'.mem_iff.mp hj')).resolve_left (fun e => he' (e ▸ hj)))
  refine ⟨m, ⟨h.inst, ⟨⟨(List.nodup_cons.mp (hu'.nodup_iff.mp h.run.lin.names)).2,
    fun j hj => (List.mem_cons.mp (hu'.mem_iff.mp (h.run.lin.rows j hj))).resolve_left
      (fun e => hn (e ▸ hj)), fun _ hi => (mem_ports.mp hi).2, h.run.lin.square⟩,
    h.run.holds, h.run.wide, hh, hs, h.run.result.trans ho⟩,
      h.atoms.subset (fun _ hi => List.mem_of_mem_erase hi)⟩, ?_, rfl, rfl, hu⟩
  have := List.length_pos_of_mem hx
  simp only [Net.price, Net.gates, m, List.length_erase_of_mem hx]
  omega

theorem Primary.blocking_side (h : Primary σ n x k p) (hg : g ∈ n.G) (hc : g.conj = true)
    (he : x = g.a ∨ x = g.b) :
    ∃ b, Fixed (cut11 σ (input11 k) p b).Dom (n.port g.dst) := by
  have op : Op σ.Dom true (n.port x) (n.port (if g.a = x then g.b else g.a)) (n.port g.dst) := by
    have hh := h.opt.run.sound g hg
    unfold Box.ok at hh
    rw [hc] at hh
    split
    · rename_i e; rw [← e]; exact hh
    · rename_i e; rw [he.resolve_left (Ne.symm e)]; exact hh.swap
  obtain ⟨b, d, hs⟩ := (show ∃ b d : Bool, Same σ.Dom (n.port g.dst)
    (fun z => (xor b (n.port x z)) && (xor d (n.port (if g.a = x then g.b else g.a) z))) from op)
  obtain ⟨c, hv⟩ := h.same.phase
  refine ⟨xor c b, ?_⟩
  have cut := cut_dom11 (inst11_of_inst37 h.inst) (coordinateEvaluation_boolLinear k)
    h.pivot h.odd (xor c b)
  apply (hs.restrict (fun z hz => ((cut z).mp hz).1)).fixed
  refine ⟨false, fun z hz => ?_⟩
  obtain ⟨hz, eq⟩ := (cut z).mp hz
  simp [hv _ hz, coord, eq]

theorem Violation.and_once (h : Violation σ n a) (hg : g ∈ n.G) (hc : g.conj = true)
    (hx : x ∈ n.X) (he : x = g.a ∨ x = g.b) : n.d x = 1 := by
  have hd : 0 < n.d x := List.count_pos_iff.mpr (h.basic.used x hx)
  obtain ⟨_, hp⟩ := h.primary hx
  have := h.bad
  apply Classical.byContradiction
  intro hn
  exact Bool.false_ne_true ((hp.no_and h.below h.large (by omega) g hg
    (he.imp Eq.symm Eq.symm)).symm.trans hc)

/-- In an ordinary counterexample to A every primary AND operand
    has a gate with at least two uses as its partner. -/
theorem Violation.and_partner (h : Violation σ n a) (hy : n.Y = [])
    (hg : g ∈ n.G) (hc : g.conj = true) (hx : x ∈ n.X)
    (he : (x = g.a ∧ y = g.b) ∨ (x = g.b ∧ y = g.a)) :
    y ∈ ids n.G ∧ 2 ≤ (refs n.G n.o).count y := by
  have hp := h.large
  have hv := h.bad
  have nd := h.opt.different (nonconstant h.inst (by omega)) g hg
  have ne : y ≠ x := by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact nd | exact nd.symm
  have ex : x = g.a ∨ x = g.b := he.imp And.left And.left
  have ey : y = g.a ∨ y = g.b := he.symm.imp And.right And.right
  have hr := h.opt.run.lin.square.size
  rw [hy, List.length_nil] at hr
  have hr' := List.eq_nil_of_length_eq_zero hr
  have mem : y ∈ n.X ∨ y ∈ ids n.G := by
    have hm : y ∈ refs n.G n.o := ey.elim
      (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2)
    simpa [Net.U, hy] using h.opt.run.chain.cover _ hm
  obtain ⟨p, prim⟩ := h.primary hx
  obtain ⟨b, hf⟩ := prim.blocking_side hg hc ex
  let τ := cut11 σ (input11 (a x)) p b
  have sub : Sub σ τ := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _)
    prim.pivot prim.odd b
  have eq : phi11 σ - phi11 τ = 4 := prim.cost_four h.below hp hv b
  obtain ⟨m, hm, hl, hmx, hmr, ht⟩ := (h.fit.sub sub).remove_lone h.opt.live
    (varies_large sub.inst (by omega)) hg hf hx (h.and_once hg hc hx ex) ex
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ prim.pivot b)
  have := h.below.large hm (by omega) hd
  have ho := h.below.same hm (by omega) hd (by omega)
  rcases mem with hm' | hm'
  · have hn := h.and_once hg hc hm' ey
    rw [n.degree (List.mem_append_left _ hm')] at hn
    have hu := ho.used y (by rw [hmx]; exact (List.mem_erase_of_ne ne).mpr hm')
    rw [Net.L, hmr, hr', List.flatten_nil, List.nil_append] at hu
    exact ((ht y ey (by omega)).1 (mem_ports.mp hu).1).elim
  refine ⟨hm', Nat.le_of_not_gt fun low => ?_⟩
  obtain ⟨hn, hu⟩ := ht y ey (by omega)
  obtain ⟨k, hk, rfl⟩ := mem_ids.mp (hu hm')
  exact hn (ho.live k hk)

#print axioms Violation.and_partner

end KnuthNet
