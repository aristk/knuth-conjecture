import KnuthConjecture.Network.AndFace

set_option autoImplicit false

/-! # A primary operand of a first AND requires a branching auxiliary -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b : Bool} {g : Box}

theorem Grant.fit_of_atom (h : Grant σ n l) (ha : Atom σ l) : Fit σ n := by
  refine ⟨h.inst,h.run,fun i hi => ?_⟩
  exact (h.inputs i hi).elim id (fun e => e.atom ha)

theorem Extra.unpaid (h : Extra σ n a q l) (hs : Sub σ τ) (run : Runs τ.Dom (target τ) m)
    (hx : m.X ⊆ n.X.erase q) (hv : m.v = n.v) : Fit τ m := by
  refine ⟨hs.inst,run,?_⟩
  intro i hi
  rw [hv]
  exact hs.atoms _ (atom_iff.mpr (.inr ⟨_,h.primary (hx hi),(h.reads _ (hx hi)).2⟩))

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem and_once (hi : i ∈ n.X) (hg : FirstAnd n g) (gi : g.reads i) : n.d i = 1 := by
  by_cases e : i = q
  · subst i
    have := h.paid_degree
    have hi' : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ hi)
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun e => this.2 e ⟨_,hg.gate,hg.conj,gi⟩)) hi'
  exact h.single ((List.mem_erase_of_ne e).mpr hi) hg.gate hg.conj gi

theorem block_input (hi : i ∈ n.X) (hj : j ∈ n.Y) (dj : n.d j ≤ 2)
    (hf : AndFace σ n g i t p b) (gj : g.reads j) (hc : cost11 σ t p b ≤ 6) :
    ∃ m, Grant (cut11 σ t p b) m l ∧ m.price + 4 ≤ n.price := by
  have ht := h.grant.sub (hf.sub b)
  have := h.big
  unfold cost11 at hc
  obtain ⟨hr,hp⟩ := h.basic.normal.private hj
    (List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem hj)) dj
  have hd := h.and_once hi hf.first hf.reads
  have ready := ht.run.ready_input h.basic hi hd (hf.first.port hf.reads) hj hr hp
  obtain ⟨m,run,hx,hv,fee⟩ := hf.first.skip_private ht.run h.basic
    (varies_large ht.inst (by omega)) hf.reads gj (h.opt.run.lin.sep hi hj)
    (hf.fixed b) hf.blocked hp ready
  exact ⟨m,ht.keep run hx (by intro i _;rw [Net.port,hv];rfl),by omega⟩

theorem no_private (hi : i ∈ n.X) (hj : j ∈ n.Y) (dj : n.d j ≤ 2)
    (hg : FirstAnd n g) (gi : g.reads i) (gj : g.reads j) : False := by
  have big := h.big
  by_cases ne : i = q
  · subst i
    obtain ⟨p,b,hf⟩ := hg.face gi h.opt.run h.grant.inst h.linear h.value
      (h.opt.nonconstant h.varies _ h.input)
    have fit (d) (hd : cost11 σ l p d ≤ 6) :
        ∃ m, Fit (cut11 σ l p d) m ∧ m.price + 2 ≤ n.price := by
      have ht := h.grant.sub (hf.sub d)
      unfold cost11 at hd
      obtain ⟨m,_,hm,hx,fee⟩ := ht.run.fix_input h.basic (varies_large ht.inst (by omega))
        h.input (hf.fixed d)
      have := h.and_once h.input hg gi
      exact ⟨m,h.unpaid (hf.sub d) hm.run (by rw [hx];exact List.Subset.refl _) hm.val,by omega⟩
    by_cases hc : cost11 σ l p b ≤ 6
    · obtain ⟨_,hm,fee⟩ := h.block_input h.input hj dj hf gj hc
      have fix := (h.value.symm.restrict (hf.sub b).dom).fixed (hf.fixed b)
      exact h.no_release h.linear hf.pivot hf.odd b hc fit
        (hm.fit_of_atom (atom_iff.mpr (.inl fix))) (by omega)
    have hh := hf.cheap b (by omega)
    obtain ⟨_,hm,fee⟩ := fit (!b) (by omega)
    exact h.no_release h.linear hf.pivot hf.odd (!b) (by omega) fit hm (by omega)
  have hi' := (List.mem_erase_of_ne ne).mpr hi
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.primary hi')
  obtain ⟨b,hb⟩ := h.opt.run.blocking_cut h.grant.inst (coordinateEvaluation_boolLinear _)
    (h.reads _ hi').2 hp ho hg.gate hg.conj gi
  have hf : AndFace σ n g i (input11 (a i)) p b :=
    ⟨h.grant.inst,hg,gi,coordinateEvaluation_boolLinear _,(h.reads _ hi').2,hp,ho,hb⟩
  have hc := h.four hi' hp ho b
  obtain ⟨_,hm,fee⟩ := h.block_input hi hj dj hf gj (by omega)
  have := hf.rank b
  unfold cost11 at hc
  have := h.limit hm (by omega) (by omega)
  unfold bill at this
  omega

theorem and_aux (hi : i ∈ n.X) (hg : FirstAnd n g) (gi : g.reads i)
    (gj : g.reads j) (ne : i ≠ j) : j ∈ n.Y ∧ 3 ≤ n.d j := by
  rcases List.mem_append.mp (hg.mem gj) with hj | hj
  · exfalso
    by_cases e : i = q
    · subst i
      exact h.no_pair ((List.mem_erase_of_ne ne.symm).mpr hj) hi ne.symm
        (h.and_once hi hg gi) hg.gate hg.conj gj gi
    exact h.no_pair ((List.mem_erase_of_ne e).mpr hi) hj ne
      (h.and_once hj hg gj) hg.gate hg.conj gi gj
  exact ⟨hj,Nat.le_of_not_gt (fun e => h.no_private hi hj (by omega) hg gi gj)⟩

end Extra

theorem PaidFront.no_paid (h : PaidFront σ n a q l) (hg : FirstAnd n g)
    (gq : g.reads q) : False := by
  obtain ⟨i,gi,ne⟩ : ∃ i, g.reads i ∧ q ≠ i := by
    have ne := h.opt.different h.varies g hg.gate
    rcases gq with rfl | rfl
    · exact ⟨_,.inr rfl,ne⟩
    exact ⟨_,.inl rfl,ne.symm⟩
  obtain ⟨hi,hd⟩ := h.and_aux h.input hg gq gi ne
  obtain ⟨I,J,r,hs,hr,hw⟩ := h.four hi hd
  obtain ⟨t,p,b,hf⟩ := h.face hg gi
  have hc := hf.six h.toExtra hs hr hw b
  have hp := h.big
  unfold cost11 at hc
  have ht := h.grant.sub (hf.sub b)
  obtain ⟨m,run,hx,hv,fee⟩ := hg.skip_primary ht.run h.basic (varies_large ht.inst (by omega))
    gi gq (hf.fixed b) hf.blocked h.input (h.and_once h.input hg gq) hs hr
  have := h.bad
  have := hf.rank b
  have := h.below.bound (h.unpaid (hf.sub b) run hx hv) (ht.inst.accepts (by omega))
    (by omega) (by omega)
  omega

#print axioms Extra.and_aux
#print axioms PaidFront.no_paid

end KnuthNet
