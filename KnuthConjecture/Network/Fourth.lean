import KnuthConjecture.Network.OneMark
import KnuthConjecture.Network.FaceBudget
import KnuthConjecture.Network.IndexFour

set_option autoImplicit false

/-! # The shape of an ordinary equality at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

structure Fourth (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Equality σ n a where
  big : 20 ≤ phi11 σ
  index : σ.Re.length + 4 = 2 * σ.Fp.length
  freeList : TriangleFree σ
  ordinary : n.Y = []

namespace Fourth

variable {σ : State145} {n : Net} {a : Nat → Nat} {q p i j : Nat} {g : Box}

theorem rows (h : Fourth σ n a) : n.R = [] :=
  List.eq_nil_of_length_eq_zero (by simpa [h.ordinary] using h.opt.run.lin.square.size)

theorem chain (h : Fourth σ n a) : Chain n.X n.G n.o := by
  simpa [Net.U,h.ordinary] using h.opt.run.chain

theorem count (h : Fourth σ n a) (hq : q ∈ n.X) : (refs n.G n.o).count q = n.d q := by
  simpa [h.rows] using (n.degree (List.mem_append_left _ hq)).symm

theorem used (h : Fourth σ n a) (hq : q ∈ n.X) : q ∈ refs n.G n.o :=
  h.opt.run.ordinary_used h.basic h.ordinary _ hq

theorem varies (h : Fourth σ n a) : ¬Fixed σ.Dom (target σ) :=
  nonconstant h.inst (by have := h.big; omega)

theorem primary (h : Fourth σ n a) (hq : q ∈ n.X) : ∃ p, Primary σ n q (a q) p :=
  h.reads.primary h.inst h.opt h.basic hq

theorem restrict (h : Fourth σ n a) (hp : Primary σ n q (a q) p) (b : Bool) :
    let τ := cut11 σ (input11 (a q)) p b
    ∃ (f : Wiring) (r : Nat), Action f n.G ∧ Forced τ.Dom n.v f n.G ∧ f n.o = some r ∧
      f q = none ∧ (∀ i ∈ n.X, i ≠ q → f i = some i) ∧ n.d q + bonus f n.G n.o ≤ 2 ∧
      (2 ≤ n.d q + bonus f n.G n.o → Live (rewrite f n.G) r ∧
        ∀ i ∈ n.X.erase q, i ∈ refs (rewrite f n.G) r) := by
  intro τ
  let k (i : Nat) : Option Nat := if i = q then none else some i
  have hc := inst11_of_inst37 h.inst
  have hs : Sub σ τ := X11.netCutSub hc (coordinateEvaluation_boolLinear _) hp.pivot hp.odd b
  obtain ⟨_,hz,hv⟩ := primary_forms h.inst h.freeList hp.real hp.pivot hp.odd b
  change phi11 τ = phi11 σ - 4 at hv
  have hq := h.big
  have hi := inst37_of_inst11 hs.inst (hs.inst.accepts (by omega)) hz
  have face : Face σ τ (input11 (a q)) b :=
    Face.cut h.inst h.freeList (coordinateEvaluation_boolLinear _) hp.pivot hp.odd hi
  have hh : Faithful τ.Dom n.v k n.X := by
    intro i _
    by_cases he : i = q
    · subst i
      exact (hp.fixed b).same (by simp [k,signal]; exact Fixed.const _ _)
    rw [show k i = some i from ite_eq_right he]
    exact Same.refl _ _
  have fit := h.fit.sub hs
  obtain ⟨f,hm,hf,ha,hforced⟩ := h.chain.propagate_fixed fit.run.sound hh
  have hfo := hf n.o h.chain.answer
  obtain ⟨r,ho⟩ : ∃ r, f n.o = some r := by
    cases he : f n.o with
    | none =>
      rw [he] at hfo
      exact (varies_large hs.inst (by omega) (fit.run.result.fixed
        (hfo.fixed (Fixed.const _ _)))).elim
    | some r => exact ⟨r,rfl⟩
  have fix : f q = none := (hm q hp.input).trans (ite_eq_left rfl)
  have old (i) (hi : i ∈ n.X) (he : i ≠ q) : f i = some i := (hm i hi).trans (ite_eq_right he)
  have arr : Arrives f n.X (n.X.erase q) := by
    intro i hi j hj
    by_cases he : i = q
    · simp [he,fix] at hj
    have := Option.some.inj ((old _ hi he).symm.trans hj)
    exact this ▸ (List.mem_erase_of_ne he).mpr hi
  have hd : Reduction τ n (n.X.erase q) (rewrite f n.G) r f := by
    have nd := h.opt.run.lin.inputs
    refine ⟨fun _ hi => List.mem_of_mem_erase hi,nd.erase _,?_,
      fun i hi => old _ (List.mem_of_mem_erase hi) (nd.mem_erase_iff.mp hi).1,
      arr,hf,ho,h.chain.rewrite_ok ha arr
        (fun _ hi => h.chain.sep (List.mem_of_mem_erase hi)) ho,
      h.chain.rewrite_sound fit.run.sound hf,ha.routing⟩
    rw [List.length_erase_of_mem hp.input]
    have := List.length_pos_of_mem hp.input
    omega
  obtain ⟨hlim,hmore⟩ := hd.tight h.toEquality h.big h.index h.ordinary face
    (cut_dim11 _ hp.pivot b) hv
  have he := h.chain.mark_fee h.basic.live ha ho hp.input fix
  rw [h.count hp.input] at he
  exact ⟨f,r,ha,hforced,ho,fix,old,by omega,fun he => hmore (by omega)⟩

#print axioms restrict

theorem degree (h : Fourth σ n a) (hq : q ∈ n.X) : 1 ≤ n.d q ∧ n.d q ≤ 2 := by
  obtain ⟨_, hp⟩ := h.primary hq
  obtain ⟨_, _, _, _, _, _, _, he, _⟩ := h.restrict hp false
  exact ⟨List.count_pos_iff.mpr (h.basic.used _ hq), by omega⟩

theorem block (h : Fourth σ n a) (hg : g ∈ n.G) (hc : g.conj = true)
    (hq : q ∈ n.X) (he : q = g.a ∨ q = g.b) :
    ∃ (f : Wiring) (r : Nat), Action f n.G ∧ f n.o = some r ∧ f q = none ∧
      (∀ i ∈ n.X, i ≠ q → f i = some i) ∧ f g.dst = none ∧ n.d q = 1 ∧
      Live (rewrite f n.G) r ∧ ∀ i ∈ n.X.erase q, i ∈ refs (rewrite f n.G) r := by
  obtain ⟨_, hp⟩ := h.primary hq
  obtain ⟨b, hb⟩ := hp.blocking_side hg hc he
  obtain ⟨f, r, ha, hf, ho, hq', hk, hl, hu⟩ := h.restrict hp b
  have hd := hf g hg (by rcases he with rfl | rfl <;> simp [hq']) hb
  have hh : ∀ i ∈ ports n.X n.G n.o, f i = none → i = q := by
    intro i hi he
    exact Classical.byContradiction fun hn => by rw [hk _ (mem_ports.mp hi).2 hn] at he; contradiction
  have := h.chain.branch_bonus ha (h.opt.different h.varies) hh (mem_ids.mpr ⟨g, hg, rfl⟩) hd
  have := (h.degree hq).1
  exact ⟨f, r, ha, ho, hq', hk, hd, by omega, hu (by omega)⟩

theorem and_once (h : Fourth σ n a) (hg : g ∈ n.G) (hc : g.conj = true)
    (hq : q ∈ n.X) (he : q = g.a ∨ q = g.b) : n.d q = 1 := by
  obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := h.block hg hc hq he
  exact hd

theorem and_partner (h : Fourth σ n a) (hg : g ∈ n.G) (hc : g.conj = true)
    (hq : q ∈ n.X) (he : (q = g.a ∧ j = g.b) ∨ (q = g.b ∧ j = g.a)) :
    j ∈ branches n.G n.o := by
  have nd := h.opt.different h.varies g hg
  have ne : j ≠ q := by rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact nd | exact nd.symm
  have hj : j = g.a ∨ j = g.b := he.symm.imp And.right And.right
  have hr : j ∈ refs n.G n.o := hj.elim
    (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2)
  obtain ⟨f, r, ha, ho, hf, hk, hb, hd, hl, hu⟩ := h.block hg hc hq (he.imp And.left And.left)
  have lost := h.chain.lost_operand ha ho hq hf hk hg he ne hb (by simp only [Nat.le_refl, h.count hq, hd])
  rcases List.mem_append.mp (h.chain.cover _ hr) with hm | hm
  · have hh := lost (by simp only [Nat.le_refl, h.count hm, h.and_once hg hc hm hj])
    exact (hh.1 (hu _ ((List.mem_erase_of_ne ne).mpr hm))).elim
  refine List.mem_filter.mpr ⟨hm, decide_eq_true (Nat.le_of_not_gt fun low => ?_)⟩
  obtain ⟨hn, hu⟩ := lost (by omega)
  obtain ⟨k, hk, rfl⟩ := mem_ids.mp (hu hm)
  exact hn (hl k hk)

theorem partner (h : Fourth σ n a) : Partner n.X n.G n.o :=
  fun _ hg hc => ⟨fun hm => h.and_partner hg hc hm (.inl ⟨rfl, rfl⟩),
    fun hm => h.and_partner hg hc hm (.inr ⟨rfl, rfl⟩)⟩

#print axioms partner

theorem first (h : Fourth σ n a) :
    ∃ g G, n.G = g :: G ∧ g.conj = false ∧ g.a ∈ n.X ∧ g.b ∈ n.X ∧
      (2 ≤ n.d g.a ∨ 2 ≤ n.d g.b) := by
  obtain ⟨g,G,hg⟩ := List.exists_cons_of_ne_nil (h.fit.program_ne_nil h.inst (by have := h.big; omega))
  have ch := h.chain
  rw [hg] at ch
  have hc : g.conj = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have := (h.partner _ (by rw [hg]; exact List.mem_cons_self) he).1 ch.1
    exact h.chain.sep ch.2.1 (List.mem_filter.mp this).1
  exact ⟨_,_,hg,hc,ch.1,ch.2.1,h.opt.front_repeat h.basic h.inst h.reads h.lowerIH h.big
    (by have := h.price; omega) hg hc ch.1 ch.2.1⟩

theorem repeated (h : Fourth σ n a) : 1 ≤ excess n.L n.X 1 := by
  obtain ⟨g, _, _, _, ha, hb, hr⟩ := h.first
  have := excess_at (P := n.L) (d := 1) ha
  have := excess_at (P := n.L) (d := 1) hb
  unfold Net.d at hr
  omega

theorem dimensions (h : Fourth σ n a) :
    n.X.length = σ.Fp.length ∧ n.G.length = σ.Fp.length + 2 ∧
      excess n.L n.X 1 + excess (refs n.G n.o) (ids n.G) 1 = 3 ∧
      σ.Fp.length ≤ 11 := by
  have hp := h.big
  have hi := h.index
  have pe : phi11 σ = 2 * (σ.Fp.length : Int) + 8 := by
    rw [phi11, h.inst.noAux]
    omega
  have hv := h.price
  have hf := ((h.reads.separates_iff h.fit.inst).mp h.separates).length
  have hh := h.opt.run.beta h.basic
  rw [h.ordinary, show excess n.L [] 2 = 0 from rfl] at hh
  have hg : n.gates = n.G.length := by simp [Net.gates, h.rows]
  have hw : n.price = n.gates + n.X.length := rfl
  have he := h.repeated
  have hc := h.opt.run.occurrences h.basic h.ordinary h.rows
  have hm := h.reads.branch_rank h.opt.run h.inst (by omega) (by omega) h.ordinary
    h.partner (by omega)
  dsimp only at hm
  omega

theorem basis (h : Fourth σ n a) : FreeOn σ (n.X.map a) := h.free h.dimensions.1

#print axioms dimensions
#print axioms basis

end Fourth
end KnuthNet
