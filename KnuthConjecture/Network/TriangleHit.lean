import KnuthConjecture.Network.GroupDeletion
import KnuthConjecture.Network.LoneOperand

set_option autoImplicit false

/-! # A repeated input excludes a direct triangle with two AND operands -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {f : Wiring} {b : Bool} {i j q u : Nat}

def AndInput (n : Net) (i : Nat) : Prop := ∃ g ∈ n.G, g.conj = true ∧ g.reads i

def HitTriangle (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∃ i ∈ n.X, ∃ j ∈ n.X, ∃ u, Direct σ u (a i) (a j) ∧ u ∉ n.X.map a ∧
    AndInput n i ∧ AndInput n j

/-- The part of the equality classification needed to prove the lower bound. -/
def HitStep (σ : State145) : Prop :=
  18 ≤ phi11 σ → σ.Re.length + 4 ≤ 2 * σ.Fp.length → ¬KnuthEquality.TriangleFree σ →
  ∀ n a, Opt σ.Dom (target σ) (Input σ) n → Reads σ n a →
    phi11 σ = (n.price : Int) + 6 → HitTriangle σ n a

theorem InputTrace.fit {M : List Nat} (h : InputTrace σ.Dom (target σ) n m M f)
    (hn : Fit σ n) : Fit σ m := by
  refine ⟨hn.inst,h.run,?_⟩
  rw [h.val,h.inputs]
  exact hn.atoms.subset fun _ ht => (mem_omit.mp ht).1

/-- A primary whose ordinary reading cost and name already exhaust
    the budget of a four-unit cut. -/
structure FullCharge (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) : Prop where
  inst : Inst37 σ
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  below : Below Lower σ
  big : 22 ≤ phi11 σ
  mem : q ∈ n.X
  cost : (n.price : Int) + 9 ≤ phi11 σ + n.d q

namespace FullCharge

variable (h : FullCharge σ n a q)
include h

theorem fit : Fit σ n := h.opt.fit (inst11_of_inst37 h.inst)

theorem fixed_charge (hi : i ∈ n.X) (hne : q ≠ i) (hf : Face σ τ (input11 (a q)) b)
    (hg : Direct τ u (a i) (a j)) :
    n.d i = 1 ∧ (AndInput n i → Contact n q i) := by
  have hp := h.big
  have he (d : Bool) : ∃ ρ, Sub σ ρ ∧ ρ.Fp.length < σ.Fp.length ∧ phi11 σ ≤ phi11 ρ + 6 ∧
      (∀ t ∈ [q,i], Fixed ρ.Dom (n.port t)) ∧ ∀ x, ρ.Dom x → x (a i) = d := by
    obtain ⟨ρ,hs,hr,hc,fq,fi⟩ := hf.pair_price hg (real_of_mem h.inst (h.reads _ h.mem).1)
      (by omega) d
    refine ⟨ρ,hs,by omega,hc,?_,fi⟩
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact ((h.reads _ h.mem).2.restrict hs.dom).fixed fq
    exact ((h.reads _ hi).2.restrict hs.dom).fixed ⟨d,fi⟩
  have hm : [q,i] ⊆ n.X := by simp [h.mem,hi]
  have hn : [q,i].Nodup := by simp [hne]
  have bad := h.cost
  have pos : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used _ hi)
  constructor
  · obtain ⟨ρ,hs,hr,hc,fix,_⟩ := he false
    have hu := h.fit.sub hs
    obtain ⟨t,run,hx,hv,price⟩ := hu.run.remove_inputs h.basic (varies_large hs.inst (by omega))
      hm hn fix
    have fit : Fit ρ t := by
      refine ⟨hs.inst,run,?_⟩
      rw [hv,hx]
      exact hu.atoms.subset fun _ ht => (mem_omit.mp ht).1
    have := h.below.large fit (by omega) hr
    simp at price
    omega
  rintro ⟨g,hm',ha,hg'⟩
  apply Classical.byContradiction
  intro nc
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hi
  obtain ⟨d,hg''⟩ := pr.blocking_side hm' ha hg'
  obtain ⟨ρ,hs,hr,hc,fix,fi⟩ := he d
  have hu := h.fit.sub hs
  obtain ⟨t,k,tr⟩ := hu.run.trace_inputs h.basic.live (varies_large hs.inst (by omega))
    hm hn fix (double_width h.basic hne nc)
  have := h.below.large (tr.fit hu) (by omega) hr
  have price := tr.price
  simp at price
  have hdif := h.opt.different (nonconstant h.inst (by omega))
  apply tr.no_fix h.opt.run.chain (Contact.apart nc hdif) (by omega)
    (List.mem_append_left _ hi) hm' hg' (by simp)
  exact hg''.restrict fun x hx => (cut_dom11 h.fit.inst (coordinateEvaluation_boolLinear _)
    pr.pivot pr.odd d x).mpr ⟨hs.dom _ hx,fi _ hx⟩

theorem contact (hf : Face σ τ (input11 (a q)) b) (hg : Direct τ u (a i) (a j))
    (proj : InputTrace τ.Dom (target τ) n m [q] f) (hi : i ∈ m.X)
    (hb : bonus f n.G n.o = 0) (hm : AndInput m i) :
    i ∈ n.X ∧ q ≠ i ∧ n.d i = 1 ∧ Contact n q i := by
  have hp := h.big
  have hi' := hi
  rw [proj.inputs] at hi'
  obtain ⟨hi',hne⟩ := mem_omit.mp hi'
  have hn : q ≠ i := Ne.symm (by simpa using hne)
  obtain ⟨hu,hc⟩ := h.fixed_charge hi' hn hf hg
  refine ⟨hi',hn,hu,?_⟩
  obtain ⟨g,ha,hb',hc'⟩ := hm
  exact (proj.and_origin h.opt.run.chain h.basic (h.opt.different (nonconstant h.inst (by omega)))
    hb hi ha hb' hc').elim id hc

end FullCharge

namespace Violation

theorem no_hit (h : Violation σ n a) (hp : 22 ≤ phi11 σ) (hq : q ∈ n.X)
    (hd : n.d q = 2) (hf : Face σ τ (input11 (a q)) b)
    (proj : InputTrace τ.Dom (target τ) n m [q] f) (hb : bonus f n.G n.o = 0) :
    ¬HitTriangle τ m a := by
  rintro ⟨i,hi,j,hj,u,hg,hu,ha,hc⟩
  have hc' : FullCharge σ n a q := ⟨h.inst,h.opt,h.basic,h.reads,h.below,hp,hq,by
    have := h.bad
    omega⟩
  obtain ⟨hi',qi,di,ci⟩ := hc'.contact hf hg proj hi hb ha
  obtain ⟨hj',qj,dj,cj⟩ := hc'.contact hf hg.swap proj hj hb hc
  have ij : i ≠ j := by
    intro e
    have := hg.rel.nd
    simp [e] at this
  have con : TwoContacts n q i j := by
    refine ⟨by simp [hq,hi',hj'],by simp [qi,qj,ij],ci,cj,hd,di,dj⟩
  have hl : ∀ g ∈ n.G, g.reads q → g.conj = false := by
    intro g hm hr
    exact Bool.eq_false_iff.mpr fun e => by have := h.and_once hm e hq hr; omega
  apply h.no_contacts hp con hl hf hg
  intro hm
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hm
  have ne : t ≠ q := by
    rintro rfl
    exact hf.outside (hg.rel.real _ (by simp : u ∈ [u,a i,a j])) et.symm
  exact hu (List.mem_map.mpr ⟨t,by rw [proj.inputs]; exact mem_omit.mpr ⟨ht,by simp [ne]⟩,et⟩)

#print axioms no_hit

end Violation

end KnuthNet
