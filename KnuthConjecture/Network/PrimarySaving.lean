import KnuthConjecture.Network.IsolatedCut
import KnuthConjecture.Network.SingleContact

set_option autoImplicit false

/-! # Savings from blocking an AND at a primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q r p i : Nat} {g : Box} {b : Bool}

namespace Primary

variable (h : Primary σ n q i p)
include h

theorem block_repeated (hg : g ∈ n.G) (hd : 2 ≤ n.d q)
    (hp : 10 < phi11 (cut11 σ (input11 i) p b))
    (hf : Fixed (cut11 σ (input11 i) p b).Dom (n.port g.dst)) :
    ∃ m, Fit (cut11 σ (input11 i) p b) m ∧ m.price + 4 ≤ n.price := by
  let τ := cut11 σ (input11 i) p b
  have hi := inst11_of_inst37 h.inst
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear _) h.pivot h.odd b
  have var := varies_large sub.inst hp
  have ht : ¬Fixed σ.Dom (target σ) := fun e => var ((sub_target hi sub).fixed (e.restrict sub.dom))
  obtain ⟨m,f,hm,hr,_,hl⟩ := h.restrict b hp
  apply Classical.byContradiction
  intro hn
  have low (t) (hv : Fit τ t) : n.price < t.price + 4 :=
    Nat.lt_of_not_ge (fun e => hn ⟨_,hv,e⟩)
  have := low _ hm
  have ho := hm.opt_of_low var (fun t hv => by have := low _ hv; omega)
  exact hr.gates_vary ((h.opt.fit hi).sub sub).run (h.opt.different ht)
    ho var (fun j hj => h.opt.only_primary hi h.basic ht h.input h.same h.pivot h.odd
      (h.opt.run.lin.ports j hj)) (by omega) _ (mem_ids.mpr ⟨_,hg,rfl⟩) hf

theorem block_private (hg : g ∈ n.G) (hq : g.reads q) (hd : n.d q = 1)
    (hr : n.d r = 1) (hm : r ∈ n.X) (he : g.reads r) (ne : r ≠ q)
    (hp : 10 < phi11 (cut11 σ (input11 i) p b))
    (hf : Fixed (cut11 σ (input11 i) p b).Dom (n.port g.dst)) :
    ∃ m, Fit (cut11 σ (input11 i) p b) m ∧ m.price + 4 ≤ n.price := by
  let τ := cut11 σ (input11 i) p b
  have hi := inst11_of_inst37 h.inst
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear _) h.pivot h.odd b
  have var := varies_large sub.inst hp
  obtain ⟨m,hfit,hl,hx,heq,drop⟩ :=
    ((h.opt.fit hi).sub sub).remove_lone h.basic.live var hg hf h.input hd hq
  apply Classical.byContradiction
  intro hn
  have ho := hfit.opt_of_low var (fun t hv => by
    have := Nat.lt_of_not_ge (show ¬t.price + 4 ≤ n.price from fun e => hn ⟨_,hv,e⟩)
    omega)
  have hu := ho.used r (by rw [hx]; exact (List.mem_erase_of_ne ne).mpr hm)
  obtain ⟨hn',_⟩ := Net.private_reader hm hr hg he
  rw [n.degree (List.mem_append_left _ hm)] at hr
  rw [Net.L,heq] at hu
  exact (drop _ he (by omega)).1 (mem_ports.mp ((List.mem_append.mp hu).resolve_left hn')).1

end Primary

/-- Every primary at an AND is private and its partner is internal. -/
def AndPorts (n : Net) : Prop :=
  ∀ g ∈ n.G, g.conj = true → ∀ q ∈ n.X, g.reads q →
    n.d q = 1 ∧ ∀ r ∈ n.X, g.reads r → r = q

/-- The part of R concerning networks without a pair of primaries
    or a repeated primary at a conjunction. -/
def SymmetryStep (σ : State145) : Prop :=
  22 ≤ phi11 σ → TriangleFree σ → ∀ n a, Equality σ n a → AndPorts n → Symmetry σ n a

theorem Equality.outside_degree (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (ip : Below PortStep σ) (ht : ¬TriangleFree σ) (hn : ¬HasDirect σ)
    (hq : q ∈ n.X) (hi : Isolated σ (a q)) :
    n.d q ≤ 2 ∧ (AndInput n q → n.d q = 1) := by
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hq
  have face := fun b => hi.primary h.inst pr.real (by omega) pr.pivot pr.odd b
  have strict := fun b => h.isolated_strict hp ip ht hn (face b) hi
  have hv := h.price
  constructor
  · have := (face false).price
    obtain ⟨m,_,hm,_,_,hl⟩ := pr.restrict false (by omega)
    have := strict false m hm
    omega
  rintro ⟨g,hg,hc,he⟩
  have : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ hq)
  by_cases hd : 2 ≤ n.d q
  · obtain ⟨b,hb⟩ := pr.blocking_side hg hc he
    have := (face b).price
    obtain ⟨m,hm,hl⟩ := pr.block_repeated hg hd (by omega) hb
    have := strict b m hm
    omega
  omega

theorem Equality.outside_partner (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (ip : Below PortStep σ) (ht : ¬TriangleFree σ) (hn : ¬HasDirect σ)
    (hq : q ∈ n.X) (hi : Isolated σ (a q))
    (hg : g ∈ n.G) (hc : g.conj = true) (he : g.reads q)
    (hr : r ∈ n.X) (hd : n.d r = 1) (hr' : g.reads r) : r = q := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hb⟩ := pr.blocking_side hg hc he
  have hs := hi.primary h.inst pr.real (by omega) pr.pivot pr.odd b
  have hv := h.price
  have := hs.price
  have hq' := (h.outside_degree hp ip ht hn hq hi).2 ⟨_,hg,hc,he⟩
  obtain ⟨m,hm,hl⟩ := pr.block_private hg he hq' hd hr hr' ne (by omega) hb
  have := h.isolated_strict hp ip ht hn hs hi m hm
  omega

#print axioms Equality.outside_degree
#print axioms Equality.outside_partner

end KnuthNet
