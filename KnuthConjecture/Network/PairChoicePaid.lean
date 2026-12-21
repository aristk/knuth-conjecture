import KnuthConjecture.Network.BranchRows

set_option autoImplicit false

/-! # A pair can be assigned while keeping the branching operand variable -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}


theorem Extra.tight (h : Extra σ n a q l) (ht : Grant τ m l) (hp : 14 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (he : (m.price : Int) + 8 ≤ phi11 τ) :
    Opt τ.Dom (target τ) (Allowed τ l) m := by
  refine ⟨ht.run,ht.sources,?_⟩
  intro w run src
  have gr : Grant τ w l := by
    refine ⟨ht.inst,run,h.linear,fun u hu => ?_⟩
    obtain ⟨_,ha,hs⟩ := src.input _ hu
    exact ha.imp (Same.atom hs) (Same.trans hs)
  have := h.earlier.paid_bound gr (ht.inst.accepts (by omega)) (by omega) hd
  omega

theorem Extra.tight_clean (h : Extra σ n a q l) (ht : Grant τ m l) (sep : Separates τ.Dom m)
    (hp : 14 ≤ phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : (m.price : Int) + 8 ≤ phi11 τ) : Inst37 τ := by
  apply inst37_of_inst11 ht.inst (ht.inst.accepts (by omega))
  apply Nat.sub_eq_zero_of_le
  apply nodup_length_le145 _ _ ht.inst.pre.Snodup
  intro u hu
  apply Classical.byContradiction
  intro hn
  obtain ⟨w,hw,eq,_⟩ := h.zero ht sep hp hd (by omega) hu hn
  obtain ⟨ρ,hs,_,_,_,hf⟩ := zero_section ht.inst (ht.inst.accepts (by omega)) (by omega) hu hn
  have ho := h.tight (ht.sub hs) (by omega) (by omega) (by omega)
  exact ho.nonconstant (varies_large hs.inst (by omega)) _ hw ((eq.restrict hs.dom).fixed hf)

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

theorem tight_cut :
    Inst37 (cut11 σ t p b) ∧ ∃ m, Opt (cut11 σ t p b).Dom (target (cut11 σ t p b))
      (Allowed (cut11 σ t p b) l) m ∧ m.X = n.X ∧ m.v = n.v := by
  obtain ⟨r,hr,_⟩ := h.full
  have hc := h.six b
  have hp := h.big
  have ht := h.grant.sub (h.cut.sub b)
  have hd := h.cut.rank b
  have hv := h.bad
  unfold cost11 at hc
  obtain ⟨S,P,mv,_,fee,_⟩ := (h.rows.pivot h.opt.run hr).clear ht.run h.basic (h.cut.fixed b)
  have no := varies_large ht.inst (by omega)
  obtain ⟨m,_,hm,hx,he⟩ := ht.run.move h.basic no mv
  have := hm.block h.cut.first.gate (h.cut.first.port (.inl rfl)) (h.cut.first.port (.inr rfl))
    h.cut.blocked (h.cut.different h.toExtra b)
  have := (h.lengths hr).1
  have := h.three
  have count := (h.basic.normal.distinct _ (h.rows.row hr)).count (a := i)
  have le : (m.price : Int) + 8 ≤ phi11 (cut11 σ t p b) := by split at count <;> omega
  have sep : Separates (cut11 σ t p b).Dom m := by
    intro x h1 y h2 he
    rw [hx,hm.val] at he
    exact h.separates _ ((h.cut.sub b).dom _ h1) _ ((h.cut.sub b).dom _ h2) he
  exact ⟨h.tight_clean (ht.rebuilt hm) sep (by omega) (by omega) le,m,
    h.tight (ht.rebuilt hm) (by omega) (by omega) le,hx,hm.val⟩

theorem distinct (hj : j ∈ n.X) (hk : k ∈ n.X) (ne : j ≠ k) :
    ¬Same (cut11 σ t p b).Dom (n.port j) (n.port k) := by
  intro same
  obtain ⟨ht,m,ho,hx,hv⟩ := h.tight_cut
  have hc := h.six b
  have hp := h.big
  unfold cost11 at hc
  have no := nonconstant ht (by omega)
  apply ne
  exact ho.distinct no _ (hx.symm ▸ hj) _ (hx.symm ▸ hk) (by rw [Net.port,Net.port,hv]; exact same)

theorem varies_pair {e : Nat} (hp : PaidPair σ n a q l j k e) (d) :
    ¬Fixed (RowPair.side σ a j k e d).Dom t ∧
    ¬Same (RowPair.side σ a j k e d).Dom t (n.port j) := by
  have aff : Affine σ.Dom t := ⟨_,h.cut.linear,Same.refl _ _⟩
  have ah := h.grant.affine j (List.mem_append_left _ hp.li)
  have lin := boolLinear_pair114 (a j) (a k)
  have hu : Same σ.Dom (xor11 (a j) (a k)) (fun x => xor (n.port j x) (n.port k x)) :=
    ((h.reads _ hp.left).2.xor (h.reads _ hp.right).2).symm
  have cut : Fixed (cut11 σ t p b).Dom t :=
    (h.cut.value.symm.restrict (h.cut.sub b).dom).fixed (h.cut.fixed b)
  constructor
  · intro hf
    rcases aff.on_half lin h.grant.inst hp.pivot hp.odd hf with e | e
    · exact h.opt.aux_varies h.varies h.basic h.rows.aux (h.cut.value.fixed e)
    exact h.distinct hp.li hp.rj hp.ne (((e.trans hu).symm.restrict (h.cut.sub b).dom).fixed cut)
  intro he
  rcases (aff.xor ah).on_half lin h.grant.inst hp.pivot hp.odd he with u | u
  · exact h.opt.aux_not_input h.varies h.basic h.rows.aux hp.li (h.cut.value.trans u)
  have eq : Same σ.Dom t (n.port k) := by
    obtain ⟨v,hv⟩ := u.trans hu
    refine ⟨v,fun x hx => ?_⟩
    have hw := hv x hx
    dsimp only at hw ⊢
    simpa [Bool.xor_assoc] using hw
  exact h.opt.aux_not_input h.varies h.basic h.rows.aux hp.rj (h.cut.value.trans eq)

theorem pair_toll (hj : j ∈ n.X.erase q) (hk : k ∈ n.X.erase q) (ne : j ≠ k) :
    ∃ τ, ¬Fixed τ.Dom t ∧
      ((Toll σ τ 4 ∧ Same τ.Dom (n.port j) (n.port k)) ∨
       (Toll σ τ 7 ∧ Fixed τ.Dom (n.port j) ∧ Fixed τ.Dom (n.port k))) := by
  obtain ⟨e,hp⟩ := h.pair hj hk ne
  have trail (d) := X11.Trail.one h.grant.inst (boolLinear_pair114 (a j) (a k)) hp.pivot hp.odd d
  by_cases cheap : ∃ d, bill σ (RowPair.side σ a j k e d) ≤ 4
  · obtain ⟨d,hc⟩ := cheap
    have := hp.rank d
    exact ⟨_,(h.varies_pair hp d).1,.inl ⟨Toll.of_one (hp.sub d)
      (by unfold drop;omega) hc (by decide) (trail d),hp.clash d⟩⟩
  obtain ⟨d,u,hu,hn,hs,_⟩ := hp.cancel
  have ht := hp.sub d
  have bound := hp.costs (fun d e => cheap ⟨d,e⟩) d
  obtain ⟨v,hv,ho,c,hc⟩ := fix_aux11 ht.inst hu hn
  have lin : BoolLinearForm (input11 u) := coordinateEvaluation_boolLinear u
  have hr := X11.netCutSub ht.inst lin hv ho c
  have hf : Fixed (cut11 _ (input11 u) v c).Dom (n.port j) :=
    (hs.restrict hr.dom).fixed ⟨c,fun x hx => ((cut_dom11 ht.inst lin hv ho c x).mp hx).2⟩
  have := cut_dim11 (input11 u) hv c
  have := hp.rank d
  unfold cost11 at hc
  refine ⟨_,?_,.inr ⟨Toll.of_pair (sub_trans ht hr) (by unfold drop;omega)
    (by unfold bill at *;omega) ((trail d).trans (.one ht.inst lin hv ho c)),
      hf,((hp.clash d).symm.restrict hr.dom).fixed hf⟩⟩
  intro hfix
  have aff : Affine (RowPair.side σ a j k e d).Dom t := ⟨_,h.cut.linear,Same.refl _ _⟩
  rcases aff.on_half lin ht.inst hv ho hfix with e | e
  · exact (h.varies_pair hp d).1 e
  exact (h.varies_pair hp d).2 (e.trans hs.symm)

#print axioms pair_toll

end BranchFace
end KnuthNet
