import KnuthConjecture.Network.Paid

set_option autoImplicit false

/-! # Cancelling an unread pair in the presence of a paid input -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {i j k p : Nat} {b : Bool} {l : Sig}

theorem PairAt.free (h : PairAt σ l i j) (hi : Inst37 σ) (hl : BoolLinearForm l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (hk : k = rep145 (sect145 σ l p b) i)
    (ht : ∃ z, Shift (cut11 σ l p b) z ∧ z k = true ∧
      ∀ t ∈ (cut11 σ l p b).S, t ≠ k → z t = false) : FlipPair σ i j := by
  let P := sect145 σ l p b
  let τ := cut11 σ l p b
  obtain ⟨z,hz,hk',hf⟩ := ht
  have sub := X11.netCutSub (inst11_of_inst37 hi) hl hp ho b
  have eq (t) (ht : t ∈ σ.Re) : z t = z (rep145 P t) :=
    hz.col (rep_colEq145 P (hi.normal.realSub t ht)).2
  obtain ⟨_,hj,_,both,_⟩ := h.members hi hp ho b
  have hzi := (eq i h.left).trans (hk ▸ hk' : z (rep145 P i) = true)
  refine ⟨_,hz.lift sub.dom,hzi,(hz.col (h.equal hp ho)).symm.trans hzi,?_⟩
  intro t ht n1 n2
  by_cases he : zeroCol145 P.Fp P.dir t = true
  · exact hz.zero_col he
  rw [eq t ht]
  apply hf _ (rep_mem_reps145 P ((mem_nz145 P _).mpr
    ⟨hi.normal.realSub _ ht,Bool.eq_false_iff.mpr he⟩))
  intro e
  have hc := (rep_colEq145 P (hi.normal.realSub _ ht)).2
  rw [e,hk] at hc
  exact (both _ ((mem_cls145 _ _ _).mpr
    ⟨hi.normal.realSub _ ht,colEq_symm145 hc⟩)).elim n1 n2

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {q i j k p : Nat} {l : Sig} {b : Bool}
  {z : Bits}

/-- If a zero group is determined by the others, its coordinate may be
    kept as the one extra form while its penalty of six disappears. -/
theorem Grant.refund (h : Grant τ n l) (hi : i ∈ τ.S) (hr : i ∉ τ.Re)
    (hu : ∀ t ∈ n.X, Same τ.Dom (n.port t) (coord i) → Same τ.Dom (n.port t) l)
    (hd : ¬∃ z, Shift τ z ∧ z i = true ∧ ∀ j ∈ τ.S, j ≠ i → z j = false) :
    ∃ ρ : State145, Grant ρ n l ∧ ρ.Fp.length = τ.Fp.length ∧ ρ.Re = τ.Re ∧
      ρ.S = τ.S.erase i ∧ ρ.Dom = τ.Dom ∧ target ρ = target τ ∧ phi11 ρ = phi11 τ + 6 := by
  obtain ⟨_,hw,hc,he⟩ := KnuthChart.witness τ.sign τ.r τ.Re
  obtain ⟨ρ,ht,hs,hR,hF,hx,hsg,hr',hdm⟩ :=
    (KnuthChart.forget h.inst hi hr hw hc he).resolve_left hd
  have ed : ρ.Dom = τ.Dom := by
    funext x
    unfold State145.Dom
    rw [hx]
    exact propext (hdm _ x)
  have et : target ρ = target τ := by rw [target,target,hsg,hr',hR]
  refine ⟨ρ,⟨ht,by rw [ed,et];exact h.run,h.linear,?_⟩,hF,hR,hs,ed,et,?_⟩
  · intro j hj
    rw [Allowed,atom_iff,ed,hs]
    rcases h.inputs _ hj with ha | he
    · rcases atom_iff.mp ha with hf | ⟨u,hu',he⟩
      · exact .inl (.inl hf)
      by_cases e : u = i
      · exact .inr (hu _ hj (e ▸ he))
      exact .inl (.inr ⟨u,(List.mem_erase_of_ne e).mpr hu',he⟩)
    exact .inr he
  have sub : ∀ t ∈ τ.Re, t ∈ τ.S.erase i := fun t ht =>
    (List.mem_erase_of_ne (show t ≠ i from fun e => hr (e ▸ ht))).mpr (h.inst.pre.realSub _ ht)
  have := nodup_length_le145 _ _ h.inst.pre.Renodup sub
  have := List.length_erase_of_mem hi
  have := List.length_pos_of_mem hi
  unfold phi11 aux145
  rw [hF,hR,hs]
  omega

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem grant : Grant σ n l := h.opt.grant (inst11_of_inst37 h.inst) h.linear

theorem phi : 10 ≤ phi11 σ := by
  have := h.bad
  have := phi_even11 σ
  omega

theorem varies : ¬Fixed σ.Dom (target σ) := nonconstant h.inst (by have := h.phi; omega)

theorem real (hi : i ∈ (n.X.erase q).map a) : i ∈ σ.Re := by
  obtain ⟨_,hu,rfl⟩ := List.mem_map.mp hi
  exact (h.reads _ hu).1

theorem uniform (hz : Shift σ z) (hp : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z))
    (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ui : i ∉ (n.X.erase q).map a)
    (uj : j ∉ (n.X.erase q).map a) (hn : z i ≠ z j) : FlipPair σ i j := by
  let f := xor11 i j
  have he := h.grant.inst
  have hm : PairAt σ f i j := ⟨hi,hj,fun _ _ => rfl⟩
  have ne : i ≠ j := fun e => hn (congrArg z e)
  obtain ⟨p,hp',hu⟩ := he.distinct i (he.pre.realSub i hi) j (he.pre.realSub j hj) ne
  have hl : BoolLinearForm f := boolLinear_pair114 i j
  have ho : f (σ.dir p) = true := bne_iff_ne.mpr hu
  have acc (b) := accepts_parallel h.inst hl hp' ho hz (bne_iff_ne.mpr hn) hp b
  have sub (b) := X11.netCutSub he hl hp' ho b
  have bad := h.bad
  have big := h.phi
  have positive (b) : 0 < cost11 σ f p b := by
    have := cut_dim11 f hp' b
    unfold cost11
    apply Int.sub_pos_of_lt
    apply Int.lt_of_not_ge
    intro he
    have := h.earlier.paid_bound (h.grant.sub (sub b)) (acc b) (by omega) (by omega)
    omega
  obtain ⟨b,hk,hr,_,both⟩ := cancelling_phase h.inst hp' hi hj ne
    (hm.survives h.inst hp' ho) (hm.equal hp' ho)
  let k := rep145 (sect145 σ f p false) i
  let τ := cut11 σ f p b
  have fee : phi11 σ - phi11 τ ≤ 6 :=
    period_price he hl hp' ho hz (bne_iff_ne.mpr hn) hp b (positive _)
  have unpaid (t) (ht : t ∈ n.X) (hs : Same τ.Dom (n.port t) (coord k)) :
      Same τ.Dom (n.port t) l := by
    by_cases e : t = q
    · subst t; exact h.value.restrict (sub b).dom
    have ht' := (List.mem_erase_of_ne e).mpr ht
    obtain ⟨hs',he'⟩ := h.reads _ ht'
    have hc := coord_equal (sub b).inst (hs.symm.trans (he'.restrict (sub b).dom))
    have ht'' : a t ∈ (n.X.erase q).map a := List.mem_map_of_mem ht'
    exact False.elim ((both _ ((mem_cls145 _ _ _).mpr ⟨he.pre.realSub _ hs',hc⟩)).elim
      (fun e => ui (e ▸ ht'')) (fun e => uj (e ▸ ht'')))
  apply hm.free h.inst hl hp' ho (b := b) (k := k) rfl
  apply Classical.byContradiction
  intro hf
  obtain ⟨ρ,hρ,hd,_,_,ed,et,eq⟩ := (h.grant.sub (sub b)).refund hk hr unpaid hf
  have ha : ρ.Accepting := by
    rw [accepts_point hρ.inst,ed,et]
    exact (accepts_point (sub b).inst).mp (acc b)
  have := cut_dim11 f hp' b
  change phi11 ρ = phi11 τ + 6 at eq
  have := h.earlier.paid_bound hρ ha (by omega) (by omega)
  omega

end Extra

#print axioms Grant.refund
#print axioms Extra.uniform

end KnuthNet
