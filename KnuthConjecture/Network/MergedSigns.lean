import KnuthConjecture.Network.SignCut

set_option autoImplicit false

/-! # Merging two signs of a triangle without assuming directness -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {W : List Nat} {u i j t k r : Nat} {z x : Bits}

structure Merged (σ τ : State145) (W : List Nat) (u i j : Nat) : Prop where
  inst : Inst37 σ
  sep : SeparateTriangle σ i j u
  perm : σ.Re.Perm (u::i::j::W)
  clean : Inst37 τ
  real : τ.Re = j :: W
  rank : τ.Fp.length + 1 = σ.Fp.length
  price : phi11 τ = phi11 σ - 2
  cut : SignCut σ τ i (triple σ u i j)
  constant : bias τ % 3 = (bias σ + signZ (triple σ u i j)) % 3
  reversed : τ.sign j = !σ.sign j
  signs : ∀ t ∈ W, τ.sign t = σ.sign t

theorem SeparateTriangle.merge (h : SeparateTriangle σ i j u) (hi : Inst37 σ)
    (hp : 12 < phi11 σ) (hw : σ.Re.Perm (u::i::j::W)) : ∃ τ, Merged σ τ W u i j := by
  let b := triple σ u i j
  obtain ⟨p,hp',ho⟩ := hi.normal.nonzero i (hi.normal.realSub i h.real)
  obtain ⟨η,he,hr,hd,_⟩ := impose (inst11_of_inst37 hi) (generator σ hp')
    (coordinateEvaluation_boolLinear _) ho (xor (σ.sign i) b)
  have cut : SignCut σ η i b := by
    intro x
    rw [hd]
    have eq (a u v : Bool) : u = xor a v ↔ xor a u = v := by decide +revert
    rw [eq]
    rfl
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have old : (j :: W) ⊆ σ.Re := fun _ hm => hw.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have co : Coordinates η (j :: W) := by
    refine ⟨List.nodup_cons.mpr hn.2.2,?_,?_,?_⟩
    · intro v hv zero
      obtain ⟨hv,ei⟩ := cut.shift.mp hv
      have eu := h.pair.dir (coordinateEvaluation_boolLinear _) hv
      change xor (v j) (v u) = v i at eu
      rw [ei,zero _ List.mem_cons_self,Bool.false_xor] at eu
      apply hv.zero_of_real hi
      intro t ht
      rcases List.mem_cons.mp (hw.mem_iff.mp ht) with rfl | hm
      · exact eu
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ei
      exact zero _ hm
    · exact fun _ ht => cut.nz hi h.real (old ht)
        (fun e => (not_or.mpr hn.2.1) (List.mem_cons.mp (e ▸ ht)))
    intro k hk r hr ne
    apply cut.sep hi (old hk) (old hr) ne
    intro pair
    have eq (l) (hl : l ∈ j :: W) (e : l = j ∨ l = u) : l = j :=
      e.resolve_right fun he => (not_or.mpr hn.1.2) (List.mem_cons.mp (he ▸ hl))
    exact ne ((eq _ hk (h.first _ _ pair)).trans (eq _ hr (h.first _ _ pair.swap)).symm)
  let s t := if t = j then !σ.sign j else σ.sign t
  obtain ⟨τ,ht⟩ := co.present he s (bias σ + signZ b)
  have hv : phi11 τ = phi11 σ - 2 := by
    rw [ht.phi,phi11,hi.noAux,hw.length_eq]
    simp only [List.length_cons]; omega
  exact ⟨τ,hi,h,hw,ht.clean (by omega),ht.real,by rw [ht.rank]; exact hr,hv,
    fun x => (ht.points x).trans (cut x),ht.constant,by rw [ht.signs]; simp [s],
    fun t hm => by rw [ht.signs]; exact ite_eq_right (fun e : t = j => hn.2.2.1 (e ▸ hm))⟩

namespace Merged

variable (h : Merged σ τ W u i j)
include h

theorem rel : Relates σ [u,i,j] :=
  h.sep.reverse.swap.pair.relates h.inst h.sep.pair.right

theorem old : W ⊆ σ.Re := fun _ hm =>
  h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))

theorem new : W ⊆ τ.Re := by rw [h.real]; exact List.subset_cons_of_subset _ (fun _ hm => hm)

theorem disjoint (ht : t ∈ W) : t ≠ u ∧ t ≠ i ∧ t ≠ j := by
  have perm : σ.Re.Perm ([u,i,j] ++ W) := h.perm
  have nd := (List.nodup_append.mp (perm.nodup_iff.mp h.inst.normal.Renodup)).2.2
  simpa using show t ∉ [u,i,j] from fun e => nd _ e _ ht rfl

theorem answer (hx : τ.Dom x) : target τ x = target σ x := by
  obtain ⟨hx',hb⟩ := (h.cut x).mp hx
  have neg : term τ x j = -term σ x j := by
    unfold term signBit xorDir
    rw [h.reversed,Bool.not_xor]
    cases xor (σ.sign j) (x j) <;> decide
  have rest (t) (ht : t ∈ W) : term τ x t = term σ x t := by
    simp [term,signBit,xorDir,h.signs t ht]
  apply Bool.eq_iff_iff.mpr
  rw [target_iff (inst11_of_inst37 h.clean),h.real,List.map_cons,List.sum_cons,
    List.map_congr_left rest,neg,h.rel.formula h.inst h.perm hx',ite_eq_left hb]
  have := h.constant
  omega

theorem isolated : Isolated τ j := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,r,hr⟩ := triangle_of_linked h.clean (by rw [h.real]; simp) hn
  have hk := (List.mem_cons.mp (h.real ▸ hr.pair.left)).resolve_left (hr.pair.primary_ne h.clean)
  have hm := (List.mem_cons.mp (h.real ▸ hr.pair.right)).resolve_left (hr.pair.swap.primary_ne h.clean)
  have p := h.disjoint hk
  rcases h.cut.lift (parityOver_boolLinear [j,k,r]) (fun _ hz => hr.direction hz) with ho | ho
  · apply (not_or.mpr ⟨p.2.1,p.1⟩ : ¬ (k = i ∨ k = u))
    apply h.sep.second k r
    refine ⟨h.old hk,h.old hm,fun _ hp => ?_⟩
    have := ho _ (generator σ hp)
    rw [parityOver,List.foldr_cons,List.foldr_cons,List.foldr_cons,List.foldr_nil,
      Bool.xor_false] at this
    exact (bxor_false145 this).symm
  apply (not_or.mpr ⟨p.2.1,p.2.2⟩ : ¬ (k = i ∨ k = j))
  apply h.sep.third k r
  refine ⟨h.old hk,h.old hm,fun q hp => ?_⟩
  have eq := ho _ (generator σ hp)
  rw [parityOver,List.foldr_cons,List.foldr_cons,List.foldr_cons,List.foldr_nil,Bool.xor_false] at eq
  have e : xor (σ.dir q j) (σ.dir q u) = σ.dir q i := h.sep.pair.sum _ hp
  exact Bool.xor_right_inj.mp (eq.trans e.symm)

theorem inside (hr : Relates τ [t,k,r]) : [t,k,r] ⊆ W := by
  have mem (l) (hm : l ∈ τ.Re) (hn : ¬Isolated τ l) : l ∈ W :=
    (List.mem_cons.mp (h.real ▸ hm)).resolve_left fun e => hn (e.symm ▸ h.isolated)
  have ht := mem _ (hr.real _ List.mem_cons_self) hr.not_isolated
  have hk := mem _ hr.pair.left (hr.perm (.swap _ _ _)).not_isolated
  have hr' := mem _ hr.pair.right (hr.perm (((List.Perm.swap _ _ _).cons _).trans
    (.swap _ _ _))).not_isolated
  simp [ht,hk,hr']

end Merged

#print axioms Merged.inside

end KnuthChart
