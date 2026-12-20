import KnuthConjecture.Network.SharedShift

set_option autoImplicit false

/-! # Triangles when every read name is isolated -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j k p : Nat} {b : Bool}

structure IsolatedReads (σ : State145) (n : Net) (a : Nat → Nat) : Prop
    extends Equality σ n a where
  isolated : ∀ t ∈ n.X.map a, Isolated σ t

namespace IsolatedReads

variable (h : IsolatedReads σ n a)
include h

theorem unread (hr : Relates σ [i,j,k]) : i ∉ n.X.map a :=
  fun hi => hr.not_isolated (h.isolated _ hi)

theorem outside {W : List Nat} (hw : σ.Re.Perm (i::j::k::W)) (hr : Relates σ [i,j,k]) :
    n.X.map a ⊆ W := by
  intro t ht
  have ne (v w x) (g : Relates σ [v,w,x]) : t ≠ v := fun e => h.unread g (e ▸ ht)
  have he := hw.mem_iff.mp (h.read_real ht)
  exact (List.mem_cons.mp ((List.mem_cons.mp ((List.mem_cons.mp he).resolve_left
    (ne _ _ _ hr))).resolve_left (ne _ _ _ (hr.perm (.swap _ _ _))))).resolve_left
      (ne _ _ _ (hr.perm (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _))))

theorem length (ht : ¬TriangleFree σ) : σ.Fp.length + 3 ≤ σ.Re.length := by
  obtain ⟨_,_,_,hr⟩ := exists_triple h.inst ht
  obtain ⟨W,hw⟩ := hr.remainder
  have := nodup_length_le145 _ _ (h.reads.nd h.opt (nonconstant h.inst
    (by have := h.large; omega))) (h.outside hw hr)
  have := h.span.length
  rw [hw.length_eq]
  simp only [List.length_map,List.length_cons] at *
  omega

theorem stays (hi : i ∈ σ.Re) (hn : i ∉ n.X.map a) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) (b : Bool) : RealReads (cut11 σ (input11 i) p b) n := by
  let l := input11 i
  let P := sect145 σ l p b
  let τ := cut11 σ l p b
  have hl : BoolLinearForm l := coordinateEvaluation_boolLinear _
  have sub : Sub σ τ := X11.netCutSub h.fit.inst hl hp ho b
  intro q hq
  have hm := List.mem_map_of_mem (f := a) hq
  have real := h.read_real hm
  have hS := h.inst.normal.realSub _ real
  have nz : zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) (a q) = false :=
    Bool.eq_false_iff.mpr fun e => hn (((primary_zero h.fit.inst
      (h.inst.normal.realSub _ hi) ho hS).mp e) ▸ hm)
  obtain ⟨hv,he⟩ := rep_colEq145 P hS
  have mem : rep145 P (a q) ∈ τ.S := (mem_reps145 P _).mpr
    ⟨(mem_nz145 P _).mpr ⟨hv,by rw [← zeroCol_congr145 _ _ he]; exact nz⟩,
      rep_idem145 P hS⟩
  refine ⟨_,?_,((h.reads q hq).2.restrict sub.dom).trans (same_of_col sub.inst he)⟩
  apply Classical.byContradiction
  intro e
  have cancel := (mem_cancel_iff h.inst hp).mpr ⟨mem,e⟩
  obtain ⟨_,pair,_⟩ := PairAt.of_cancel h.inst ho cancel real he
  exact ((pair.turn hi).relates h.inst real).not_isolated (h.isolated _ hm)

theorem charge (hi : i ∈ σ.Re) (hn : i ∉ n.X.map a) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) (b : Bool) :
    6 * ((pairZ145 (sect145 σ (input11 i) p b)).length : Int) ≤
      cost11 σ (input11 i) p b := by
  let l := input11 i
  let P := sect145 σ l p b
  let τ := cut11 σ l p b
  let Z := pairZ145 P
  have sub : Sub σ τ := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) hp ho b
  obtain ⟨ρ,fit,rank,real,empty⟩ := (h.fit.sub sub).refund_all (h.applies sub)
    (h.stays hi hn hp ho b)
  have nd : Z.Nodup := sub.inst.pre.Snodup.filter _
  have hd : (τ.Re ++ Z).Nodup := List.nodup_append.mpr ⟨sub.inst.pre.Renodup,nd,by
    rintro u hu v hv rfl
    exact ((mem_cancel_iff h.inst hp).mp hv).2 hu⟩
  have hz : Z.length ≤ aux145 τ := by
    have := nodup_length_le145 _ τ.S hd (by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact sub.inst.pre.realSub _ ht
      exact ((mem_cancel_iff h.inst hp).mp ht).1)
    rw [List.length_append] at this
    unfold aux145
    omega
  have dim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 l hp b
  have eq : phi11 ρ = phi11 τ + 6 * aux145 τ := by
    rw [phi11,phi11,rank,real,empty]; omega
  change 6 * (Z.length : Int) ≤ phi11 σ - phi11 τ
  by_cases le : phi11 ρ ≤ 14
  · have := h.large; omega
  have := h.lowerIH.large fit (by omega) (by omega)
  have := h.price
  omega

theorem unique (hr : Relates σ [i,j,k]) {u v : Nat}
    (huv : PairAt σ (input11 i) u v) : u = j ∨ u = k := by
  let l := input11 i
  have hi := hr.real _ List.mem_cons_self
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.inst.normal.realSub _ hi)
  have pair := hr.pair
  obtain ⟨b,_,_,hz,_⟩ := cancelling_phase h.inst hp pair.left pair.right
    (pair.ne hp ho) (pair.survives h.inst hp ho) (pair.equal hp ho)
  let P := sect145 σ l p b
  let Z := pairZ145 P
  have he := cost_exact11 h.fit.inst l hp b
  dsimp only at he
  have hh : 0 < hOne145 P := List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,cut_zero11 ho⟩)
  have bound : 6 * (Z.length : Int) ≤ cost11 σ l p b := h.charge hi (h.unread hr) hp ho b
  change rep145 P j ∈ Z at hz
  have := List.length_pos_of_mem hz
  have one : Z.length = 1 ∧ (pairB145 P).length = 0 := by
    unfold Z P at *
    omega
  have hu : rep145 P u ∈ Z := by
    apply Classical.byContradiction
    intro hn
    have hu := (huv.other h.inst hp ho (b := b)).mpr hn
    rw [pairZ_swap_distinct145 h.fit.inst.pre h.fit.inst.distinct l hp b] at hu
    exact (List.ne_nil_of_mem hu) (List.eq_nil_of_length_eq_zero one.2)
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp one.1
  have eq : rep145 P u = rep145 P j :=
    (List.mem_singleton.mp (ht ▸ hu)).trans (List.mem_singleton.mp (ht ▸ hz)).symm
  apply (pair.members h.inst hp ho b).2.2.2.1
  rw [← eq]
  exact (mem_cls145 _ _ _).mpr ⟨h.inst.normal.realSub _ huv.left,
    colEq_symm145 (rep_colEq145 P (h.inst.normal.realSub _ huv.left)).2⟩

theorem separate (hr : Relates σ [i,j,k]) : SeparateTriangle σ i j k :=
  ⟨hr.real _ List.mem_cons_self,hr.pair,fun _ _ => h.unique hr,
    fun _ _ => h.unique (hr.perm (.swap _ _ _)),
    fun _ _ => h.unique (hr.perm (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)))⟩

#print axioms separate

end IsolatedReads

end KnuthNet
