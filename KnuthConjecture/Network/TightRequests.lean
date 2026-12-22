import KnuthConjecture.Network.SectionPrice

set_option autoImplicit false

/-! # Restrictions on pairs and triples of tight requests -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n : Net} {v : Values} {X : List Nat} {I J : Rows}
    {q i p : Nat} {l t : Sig} {W : List Nat} {α β : Int}

structure TightRequests (σ : State145) (v : Values) (W : List Nat) : Prop where
  inst : Inst11 σ
  atoms : Atoms σ v W
  nd : W.Nodup
  exact_fee : ∀ ⦃τ α⦄, MeasuredPlan σ τ v W α 0 → (∀ i ∈ W, Fixed τ.Dom (wire v i)) → α ≤ 0

theorem CycleBlock.tight (h : CycleBlock σ n a q I J) :
    TightRequests σ n.v (places n.X I) :=
  ⟨h.fit.inst,fun _ e => h.fit.atoms _ (places.mem.mp e).2,h.unique,fun _ _ => h.no_discount⟩

theorem MeasuredPlan.cons (hi : Inst11 σ) (off : i ∉ W) (ht : Toll σ τ α) (fee : α ≤ 4)
    (fix : Fixed τ.Dom (wire v i)) (hr : Fixed σ.Dom (wire v i) → σ = τ)
    (k : MeasuredPlan τ ρ v W β 0) : MeasuredPlan σ ρ v (i::W) (4 - α + β) 0 := by
  intro X Y R P w h hv ha hX hw
  rw [← hw i List.mem_cons_self] at fix hr
  obtain ⟨S,Q,h1,hn⟩ := h.measured_fix hv hi (ha _ (hX _ List.mem_cons_self))
    (hX _ List.mem_cons_self) ht fee fix hr
  have ne (j) (hj : j ∈ W) : j ≠ i := fun e => off (e ▸ hj)
  obtain ⟨_,_,_,h2⟩ := k h1.move.lin h1.move.holds (h1.toStep.atoms ha)
    (fun j e => (List.mem_erase_of_ne (ne j e)).mpr (hX _ (List.mem_cons_of_mem _ e)))
    (fun _ e => hw _ (List.mem_cons_of_mem _ e))
  refine ⟨_,_,_,(h1.trans h2 (.inl rfl)).mono ?_ (by simp)⟩
  rw [fees_head off (fun j hj => hn j (ne j hj))]
  split <;> omega

namespace TightRequests

theorem perm (h : TightRequests σ v W) (hp : W.Perm X) :
    TightRequests σ v X :=
  ⟨h.inst,fun _ e => h.atoms _ (hp.mem_iff.mpr e),hp.nodup_iff.mp h.nd,
    fun _ _ plan f => h.exact_fee (MeasuredPlan.perm plan hp.symm) (fun _ e => f _ (hp.mem_iff.mp e))⟩

theorem variable_sum (h : TightRequests σ v W) (he : W ≠ []) : ¬Fixed σ.Dom (par v W) := by
  obtain ⟨τ,c,_,plan,hf,non⟩ := select_singles h.inst h.atoms h.nd _ (base σ)
  have := h.exact_fee plan.plan hf
  exact (non (by omega)).2 he

variable (h : TightRequests σ v (i::W))
include h

theorem variable_head : ¬Fixed σ.Dom (wire v i) := by
  intro hf
  have spec : Atoms σ v W := fun _ e => h.atoms _ (List.mem_cons_of_mem _ e)
  obtain ⟨τ,c,sub,pl,f,_⟩ := choose_singles h.inst spec _ (base σ)
  have := h.exact_fee (MeasuredPlan.cons h.inst (List.nodup_cons.mp h.nd).1
    (Toll.refl h.inst) (by decide) hf (fun _ => rfl) pl) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hf.restrict sub.dom
      exact f _ hj)
  split at this <;> omega

theorem step (ht : Toll σ τ α) (le : α ≤ 4) (hf : Fixed τ.Dom (wire v i)) :
    4 ≤ α ∧ TightRequests τ v W := by
  obtain ⟨off,nd⟩ := List.nodup_cons.mp h.nd
  have test {ρ c} (plan : MeasuredPlan τ ρ v W c 0) (sub : Sub τ ρ)
      (fix : ∀ l ∈ W, Fixed ρ.Dom (wire v l)) : 4 - α + c ≤ 0 := by
    apply h.exact_fee (MeasuredPlan.cons h.inst off ht le hf (fun e => (h.variable_head e).elim) plan)
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact hf.restrict sub.dom
    exact fix _ hl
  have ha : Atoms τ v W := fun _ e => ht.sub.atoms _ (h.atoms _ (List.mem_cons_of_mem _ e))
  obtain ⟨ρ,c,sub,plan,fix,_⟩ := select_singles ht.sub.inst ha nd _ (base τ)
  have := test plan.plan sub fix
  refine ⟨by omega,ht.sub.inst,ha,nd,?_⟩
  intro η β k f
  have sk : Sub τ η := by
    have line : Lin W [] [] [] := by
      exact ⟨by simpa,by simp,by simp,Square.nil⟩
    obtain ⟨_,_,_,m⟩ := k line (w := v) (by intro r hr;simp at hr)
      ha (fun _ e => e) (fun _ _ => rfl)
    exact m.sub
  have := test k sk f
  omega

theorem price (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (e : Same σ.Dom (wire v i) l) (b : Bool) :
    cost11 σ l p b = 4 ∧ TightRequests (cut11 σ l p b) v W := by
  have one (c) (le : cost11 σ l p c ≤ 4) :
      4 ≤ cost11 σ l p c ∧ TightRequests (cut11 σ l p c) v W := by
    have hs := X11.netCutSub h.inst hl hp ho c
    have fixed := (e.restrict hs.dom).fixed
      (show Fixed (cut11 σ l p c).Dom l from
        ⟨c,fun x hx => ((cut_dom11 h.inst hl hp ho c x).mp hx).2⟩)
    by_cases ge : 4 ≤ cost11 σ l p c
    · exact h.step (Toll.of_one hs (by rw [cut_drop hp];omega) (Int.le_refl _) ge
        (.one h.inst hl hp ho c)) le fixed
    have := cost_even11 σ l p c
    change bill σ (cut11 σ l p c) % 2 = 0 at this
    change ¬4 ≤ bill σ (cut11 σ l p c) at ge
    have cheap : Toll σ (cut11 σ l p c) 3 :=
      ⟨hs,by omega,by rw [cut_drop hp];omega,(X11.Trail.one h.inst hl hp ho c).weaken (by omega)⟩
    have := (h.step cheap (by decide) fixed).1
    omega
  have hc : cost11 σ l p b ≤ 4 := by
    apply Int.le_of_not_gt
    intro gt
    obtain ⟨u,hu,eq⟩ := (atom_iff.mp (h.atoms i List.mem_cons_self)).resolve_left h.variable_head
    have hz : zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) u = true := by
      rw [zeroCol_true145]
      intro t ht
      have fix : Fixed (cut11 σ l p b).Dom (coord u) :=
        (((eq.symm.trans e).restrict (X11.netCutSub h.inst hl hp ho b).dom).fixed
          ⟨b,fun y hy => ((cut_dom11 h.inst hl hp ho b y).mp hy).2⟩)
      let τ := cut11 σ l p b
      have he := fix.eq (base τ) (dom_translate (base τ) (generator τ ht))
      change τ.x0 u = xor (τ.x0 u) (τ.dir t u) at he
      exact Bool.xor_right_inj.mp (he.symm.trans (Bool.xor_false _).symm)
    have bound := cost_col11 h.inst l hp b hu hz
    have := (one (!b) (by split at bound <;> omega)).1
    split at bound <;> omega
  exact ⟨Int.le_antisymm hc (one _ hc).1,(one _ hc).2⟩

theorem real : ∃ u ∈ σ.Re, Same σ.Dom (wire v i) (coord u) := by
  obtain ⟨u,hu,eq⟩ := (atom_iff.mp (h.atoms i List.mem_cons_self)).resolve_left h.variable_head
  obtain ⟨p,hp,ho⟩ := h.inst.nonzero u hu
  have prices := h.price (l := input11 u) (coordinateEvaluation_boolLinear _) hp ho eq
  refine ⟨u,?_,eq⟩
  apply Classical.byContradiction
  intro hn
  have he := cost_input11 h.inst hu hp ho true
  rw [ite_eq_right hn,(prices _).1,(prices _).1] at he
  omega

omit h in
theorem real_at (ht : TightRequests σ v W) (hi : i ∈ W) :
    ∃ u ∈ σ.Re, Same σ.Dom (wire v i) (coord u) :=
  (ht.perm (List.perm_cons_erase hi)).real

theorem tail_sum (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (e : Same σ.Dom (wire v i) l) (b : Bool) (sum : Same σ.Dom t (par v (i::W))) :
    Same (cut11 σ l p b).Dom t (par v W) := by
  have hs := X11.netCutSub h.inst hl hp ho b
  obtain ⟨c,hc⟩ := (e.restrict hs.dom).fixed
    ⟨b,fun x hx => ((cut_dom11 h.inst hl hp ho b x).mp hx).2⟩
  apply (sum.restrict hs.dom).trans
  exact Same.of_phase (b := c) fun x hx => congrArg (fun z => xor z (par v W x)) (hc _ hx)

end TightRequests

end KnuthNet

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {x : Bits} {i j p u v w : Nat} {l : Sig} {b : Bool}

/-! ## Signs which survive both sections -/

theorem column_of_same (e : Same σ.Dom (coord i) (coord j)) :
    colEq145 σ.Fp σ.dir i j = true := by
  rw [colEq_true145]
  intro q hq
  have he := e.diff (base σ) (dom_translate (base σ) (generator σ hq))
  simpa [coord,xorDir] using he

theorem section_rep (hi : Inst11 σ) (hu : u ∈ σ.Re) (hk : w ∈ (cut11 σ l p b).S)
    (e : Same (cut11 σ l p b).Dom (coord u) (coord w)) :
    let P := sect145 σ l p b
    rep145 P u = w ∧ u ∈ mem145 P w := by
  intro P
  obtain ⟨eq,hz⟩ := (rep_eq_iff145 P hk (hi.pre.realSub u hu)).mpr
    (colEq_symm145 (column_of_same e))
  exact ⟨eq,eq ▸ mem_mem145 P hu hz⟩

theorem merged_opposite (hi : Inst11 σ) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (hu : u ∈ σ.Re) (hv : v ∈ σ.Re) (ne : u ≠ v)
    (e : Same (cut11 σ l p b).Dom (coord u) (coord v))
    (hk : w ∈ (cut11 σ l p b).S) (rep : Same (cut11 σ l p b).Dom (coord u) (coord w))
    (hx : (cut11 σ l p b).Dom x) (opp : signBit σ x u ≠ signBit σ x v) :
    w ∉ (cut11 σ l p b).Re := by
  let P := sect145 σ l p b
  have pair := PairAt.of_col11 hi ho hu hv ne (column_of_same e)
  have he := (pair.cancels11 hi hp ho hx).mpr opp
  rw [(section_rep hi hu hk rep).1] at he
  intro hr
  have hz : (mem145 P w).length = 2 ∧ mcoef145 P w % 3 = 0 :=
    of_decide_eq_true (List.mem_filter.mp he).2
  exact of_decide_eq_true (List.mem_filter.mp hr).2 hz.2

private theorem gam_one (s u w : Bool) :
    decide ((if xor u w then 2 * (if s then 2 else 1) else (if s then 2 else 1)) % 3 = 2) =
      xor s (xor u w) := by
  rw [PairAt.gam_phase]
  split <;> simp_all

theorem section_sign (hi : Inst11 σ) (hp : p ∈ σ.Fp) (hu : u ∈ σ.Re)
    (hw : w ∈ (cut11 σ l p b).Re) (e : Same (cut11 σ l p b).Dom (coord u) (coord w))
    (hv : v ∈ (cut11 σ l p (!b)).Re)
    (alt : Same (cut11 σ l p (!b)).Dom (coord u) (coord v))
    (hx : (cut11 σ l p b).Dom x) :
    signBit (cut11 σ l p b) x w = signBit σ x u := by
  let P := sect145 σ l p b
  have hk := (cut_inst11 hi l hp b).pre.realSub _ hw
  obtain ⟨eq,hm⟩ := section_rep hi hu hk e
  have eh := (section_rep hi hu ((cut_inst11 hi l hp (!b)).pre.realSub _ hv) alt).1
  change rep145 P u = v at eh
  have he : v = w := eh.symm.trans eq
  rw [he] at hv
  change u ∈ mem145 P w at hm
  have hl : (mem145 P w).length ≤ 2 :=
    Nat.le_trans (nodup_length_le145 _ _ (show (mem145 P w).Nodup from hi.pre.Renodup.filter _)
      (fun _ ht => (mem_cls_of_mem145 P hi.pre.realSub ht).1))
      (section_cls_le_distinct145 hi.pre hi.distinct l p b w)
  have hn : (mem145 P w).length ≠ 2 := by
    intro h2
    have hz := (phase_swap_distinct145 hi.pre hi.distinct hp b hk h2).mpr
      (of_decide_eq_true (List.mem_filter.mp hw).2)
    exact of_decide_eq_true (List.mem_filter.mp hv).2 hz
  have hx' : x u = xor (x w) (xor (P.x0 u) (P.x0 w)) :=
    dom_colEq145 (cut_inst11 hi l hp b).pre.chart hx (column_of_same e)
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp
    (show (mem145 P w).length = 1 from by have := List.length_pos_of_mem hm; omega)
  rw [hk,List.mem_singleton] at hm
  subst k
  change xor (decide (mcoef145 P w % 3 = 2)) (x w) = xor (P.sign u) (x u)
  rw [mcoef145,hk,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    gam145,kappa145,coeff145,eq,gam_one,hx']
  simp [Bool.xor_left_comm,Bool.xor_comm]

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {v : Values} {x : Bits} {i j p : Nat} {l : Sig} {b : Bool} {u w e : Nat}
    {W : List Nat}

/-! ## Lower bounds for sections by a sum of two tight requests -/

namespace TightRequests

theorem pair_form (ei : Same σ.Dom (wire v i) (coord u)) (ej : Same σ.Dom (wire v j) (coord w)) :
    Same σ.Dom (par v [i,j]) (xor11 u w) := by
  rw [show par v [i,j] = fun x => xor (wire v i x) (wire v j x) by
    funext x; simp [par,wire,parityOver]]
  exact ei.xor ej

theorem pair_bound (h : TightRequests σ v [i,j])
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (sum : Same σ.Dom l (par v [i,j])) (hu : u ∈ σ.Re) (hw : w ∈ σ.Re)
    (ei : Same σ.Dom (wire v i) (coord u)) (ej : Same σ.Dom (wire v j) (coord w))
    (hx : (cut11 σ l p b).Dom x) :
    (if signBit σ x u ≠ signBit σ x w then 8 else 4) ≤ cost11 σ l p b := by
  have ha : BoolLinearForm (input11 u) := coordinateEvaluation_boolLinear _
  have hs := h.inst.pre.realSub u hu
  obtain ⟨q,hq,hq'⟩ := h.inst.nonzero u hs
  have low (d) : let τ := cut11 σ (input11 u) q d
      ∃ r ∈ τ.Fp, l (τ.dir r) = true ∧ 8 ≤ cost11 σ (input11 u) q d + cost11 τ l r b := by
    intro τ
    obtain ⟨fee,k⟩ := h.price ha hq hq' ei d
    have e : Same τ.Dom (wire v j) l := by
      rw [show wire v j = par v [j] by funext x; simp [par,wire,parityOver]]
      exact (h.tail_sum ha hq hq' ei d sum).symm
    obtain ⟨r,hr,hv⟩ := affine_pivot hl (fun hf => k.variable_head (e.fixed hf))
    refine ⟨r,hr,hv,?_⟩
    rw [fee,(k.price hl hr hv e b).1];decide
  obtain ⟨a,ha',rep,le⟩ := swap_price h.inst hl hp ho hs hq hq' b (fun _ => 8) low
  split
  · rename_i opp
    have ne : u ≠ w := fun e => opp (congrArg _ e)
    have eq : Same (cut11 σ l p b).Dom (coord u) (coord w) := by
      obtain ⟨d,hd⟩ := (sum.trans (pair_form ei ej)).phase
      apply Same.of_phase (b := xor d b)
      intro y hy
      obtain ⟨hy',e⟩ := (cut_dom11 h.inst hl hp ho b y).mp hy
      have hh := hd y hy'
      rw [e] at hh
      simp [coord,hh,xor11,Bool.xor_left_comm,Bool.xor_comm]
    have hn := merged_opposite h.inst hp ho hu hw ne eq ha' rep hx opp
    rw [ite_eq_right hn] at le
    omega
  split at le <;> omega

end TightRequests

/-! ## A tight sum of three costs six on each side -/

namespace TightRequests

private theorem signs (σ : State145) (w c : Nat) :
    Same σ.Dom (xor11 w c) (fun x => xor (signBit σ x w) (signBit σ x c)) :=
  ((Same.of_phase (D := σ.Dom) (f := coord w) (g := fun x => signBit σ x w)
    (b := σ.sign w) (fun _ _ => by simp [signBit,coord,xorDir])).xor
      (Same.of_phase (f := coord c) (b := σ.sign c) (fun _ _ => by simp [signBit,coord,xorDir])))

theorem triple_bound (h : TightRequests σ v [i,j,e])
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (sum : Same σ.Dom l (par v [i,j,e])) (b : Bool) : 6 ≤ cost11 σ l p b := by
  obtain ⟨u,hu,ei⟩ := h.real
  obtain ⟨w,hw,ej⟩ := h.real_at (i := j) (by simp)
  obtain ⟨c,hc,ee⟩ := h.real_at (i := e) (by simp)
  have ha : BoolLinearForm (input11 u) := coordinateEvaluation_boolLinear _
  have hs := h.inst.pre.realSub u hu
  obtain ⟨q,hq,hq'⟩ := h.inst.nonzero u hs
  obtain ⟨a,phase⟩ := (sum.trans (ei.xor ((pair_form ej ee).trans (signs σ w c)))).phase
  let C (d : Bool) : Int := if d = xor a b then 8 else 12
  have low (d) : let τ := cut11 σ (input11 u) q d
      ∃ r ∈ τ.Fp, l (τ.dir r) = true ∧ C d ≤ cost11 σ (input11 u) q d + cost11 τ l r b := by
    intro τ
    obtain ⟨fee,k⟩ := h.price ha hq hq' ei d
    have eq : Same τ.Dom l (par v [j,e]) := h.tail_sum ha hq hq' ei d sum
    obtain ⟨r,hr,hv⟩ := affine_pivot hl (fun hf =>
      k.variable_sum (by simp) (eq.symm.fixed hf))
    let x := (cut11 τ l r b).x0
    have hx : (cut11 τ l r b).Dom x := base _
    obtain ⟨ht,eb⟩ := (cut_dom11 k.inst hl hr hv b x).mp hx
    obtain ⟨h0,ed⟩ := (cut_dom11 h.inst ha hq hq' d x).mp ht
    have keep {y z : Nat} (hy : y ∈ [j,e]) (hz : z ∈ σ.Re)
        (old : Same σ.Dom (wire v y) (coord z)) :
        ∃ s ∈ τ.Re, Same τ.Dom (wire v y) (coord s) ∧ signBit τ x s = signBit σ x z := by
      obtain ⟨s,h1,e1⟩ := k.real_at hy
      obtain ⟨t,h2,e2⟩ := (h.price ha hq hq' ei (!d)).2.real_at hy
      exact ⟨s,h1,e1,section_sign h.inst hq hz h1
        ((old.symm.restrict (X11.netCutSub h.inst ha hq hq' d).dom).trans e1) h2
        ((old.symm.restrict (X11.netCutSub h.inst ha hq hq' (!d)).dom).trans e2) ht⟩
    obtain ⟨s,h1,e1,hj⟩ := keep (by simp) hw ej
    obtain ⟨t,h2,e2,he⟩ := keep (by simp) hc ee
    have le := k.pair_bound hl hr hv eq h1 h2 e1 e2 hx
    rw [hj,he] at le
    refine ⟨r,hr,hv,?_⟩
    rw [fee]
    unfold C τ
    by_cases ne : signBit σ x w ≠ signBit σ x c
    · rw [ite_eq_left ne] at le
      split <;> omega
    rw [ite_eq_right ne] at le
    have aux := phase x h0
    change l x = xor a (xor (x u) (xor (signBit σ x w) (signBit σ x c))) at aux
    change x u = d at ed
    rw [eb,ed,Classical.not_not.mp ne,Bool.xor_self,Bool.xor_false] at aux
    rw [ite_eq_left (show d = xor a b by rw [aux];simp)]
    omega
  obtain ⟨s,_,_,le⟩ := swap_price h.inst hl hp ho hs hq hq' b C low
  have total : C false + C true = 20 := by unfold C;cases xor a b <;> decide
  rw [total] at le
  split at le <;> omega

theorem long_bound (h : TightRequests σ v W) (hw : 3 ≤ W.length)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (sum : Same σ.Dom l (par v W)) (b : Bool) : 6 ≤ cost11 σ l p b := by
  induction W generalizing σ p with
  | nil => simp at hw
  | cons i W ih =>
    simp only [List.length_cons] at hw
    by_cases long : 3 ≤ W.length
    · obtain ⟨u,hu,ei⟩ := h.real
      have ha : BoolLinearForm (input11 u) := coordinateEvaluation_boolLinear _
      have hs := h.inst.pre.realSub u hu
      obtain ⟨q,hq,hq'⟩ := h.inst.nonzero u hs
      have low (d) : let τ := cut11 σ (input11 u) q d
          ∃ r ∈ τ.Fp, l (τ.dir r) = true ∧ 10 ≤ cost11 σ (input11 u) q d + cost11 τ l r b := by
        intro τ
        obtain ⟨fee,k⟩ := h.price ha hq hq' ei d
        have eq := h.tail_sum ha hq hq' ei d sum
        obtain ⟨r,hr,hv⟩ := affine_pivot hl (fun hf =>
          k.variable_sum (by rintro rfl;simp at long) (eq.symm.fixed hf))
        refine ⟨r,hr,hv,?_⟩
        rw [fee]
        unfold τ
        have := ih k long hr hv eq
        omega
      obtain ⟨s,_,_,le⟩ := swap_price h.inst hl hp ho hs hq hq' b (fun _ => 10) low
      split at le <;> omega
    obtain _|⟨j,S⟩ := W
    · simp at hw
    simp only [List.length_cons] at hw long
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show S.length = 1 by omega)
    exact h.triple_bound hl hp ho sum b

theorem long_price (h : TightRequests σ v W) (hw : 3 ≤ W.length)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (sum : Same σ.Dom l (par v W)) (b : Bool) : cost11 σ l p b = 6 := by
  have := cost_avg11 h.inst l hp b
  have := h.long_bound hw hl hp ho sum b
  have := h.long_bound hw hl hp ho sum (!b)
  omega

#print axioms long_price

end TightRequests

end KnuthNet
