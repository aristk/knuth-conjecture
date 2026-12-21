import KnuthConjecture.Network.PaidRefund

set_option autoImplicit false

/-! # The common kernel with a single additional linear form -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j k : Nat} {U : List Nat}

theorem length_of_forms (hi : Inst11 σ) (L : List Sig) (hl : ∀ l ∈ L, BoolLinearForm l)
    (hk : ∀ z, Shift σ z → (∀ l ∈ L, l z = false) → z = fun _ => false) :
    σ.Fp.length ≤ L.length := by
  let B := chartDirs σ.Fp σ.dir
  let M := L.map (fun l => B.map l)
  have he : Ann0_145 σ.Fp.length M := by
    intro v hv ho
    have hz : Shift σ (spanShift B v) := ⟨v,by funext i; simp [B]⟩
    have eq := hk _ hz (fun l hm => (linear_dot11 (hl l hm) B v).trans
      (ho _ (List.mem_map.mpr ⟨l,hm,rfl⟩)))
    apply ann0_forms37 σ.Fp σ.Fp σ.dir hi.pre.chart (fun _ e => e) _ hv
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact (spanShift_chart37 σ.Fp σ.dir v i).symm.trans (congrFun eq _)
  have := length_ge_of_ann0_145 σ.Fp.length M (by
    intro m hm
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
    simp [B,chartDirs]) he
  simpa [M] using this

theorem FlipPair.symm (h : FlipPair σ i j) : FlipPair σ j i := by
  obtain ⟨z,hz,hi,hj,he⟩ := h
  exact ⟨_,hz,hj,hi,fun t ht n1 n2 => he t ht n2 n1⟩

theorem FlipPair.join (h : FlipPair σ i k) (g : FlipPair σ j k)
    (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ne : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    FlipPair σ i j := by
  obtain ⟨z,hz,zi,zk,hf⟩ := h
  obtain ⟨w,hw,wj,wk,hg⟩ := g
  refine ⟨_,hz.add hw,by simp [xorDir,zi,hg i hi ne ik],
    by simp [xorDir,wj,hf j hj ne.symm jk],?_⟩
  intro t ht n1 n2
  by_cases e : t = k
  · simp [xorDir,e,zk,wk]
  simp [xorDir,hf _ ht n1 e,hg _ ht n2 e]

/-- If every pair of unread signs can be flipped alone, all but one
    of them are pivots in any basis containing a read sign. -/
theorem flip_bound (hi : Inst37 σ) (ht : i ∈ σ.Re) (hu : i ∈ U)
    (flip : ∀ j ∈ σ.Re, j ∉ U → ∀ k ∈ σ.Re, k ∉ U → j ≠ k → FlipPair σ j k) :
    σ.Re.length ≤ U.length + σ.Fp.length := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero i (hi.normal.realSub i ht)
  let W := σ.Fp.erase p
  have len : W.length + 1 = σ.Fp.length := by
    have := List.length_pos_of_mem hp
    rw [show W = σ.Fp.erase p from rfl,List.length_erase_of_mem hp]
    omega
  by_cases hx : ∃ t ∈ σ.Re, t ∉ U ∧ t ∉ W
  · obtain ⟨t,ht',tu,tw⟩ := hx
    have sub (j) (hj : j ∈ σ.Re) : j ∈ U ++ (t :: W) := by
      by_cases ju : j ∈ U
      · exact List.mem_append_left _ ju
      by_cases jw : j ∈ W
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ jw)
      suffices j = t from List.mem_append_right _ (List.mem_cons.mpr (.inl this))
      apply Classical.byContradiction
      intro ne
      obtain ⟨z,hz,zj,_,rest⟩ := flip j hj ju t ht' tu ne
      have zero (u) (hm : u ∈ σ.Fp) (hn : u ≠ p) : z u = false :=
        have hw : u ∈ W := (List.mem_erase_of_ne hn).mpr hm
        rest u (real_of_mem hi (hi.normal.pivotsSub _ hm))
          (fun e => jw (e ▸ hw)) (fun e => tw (e ▸ hw))
      have zp : z p = true := by
        obtain ⟨u,hm,he⟩ := hz.nonzero (inst11_of_inst37 hi)
          (fun eq => Bool.false_ne_true ((congrFun eq j).symm.trans zj))
        exact (show u = p from Classical.byContradiction fun hn =>
          Bool.false_ne_true ((zero u hm hn).symm.trans he)) ▸ he
      have eq : z = σ.dir p := by
        apply coset_unique_a1 _ _ hi.normal.chart _ _ _ hz (generator σ hp)
        intro u hm
        rw [hi.normal.chart.coordinate _ hp _ hm]
        by_cases e : u = p
        · simp [e,zp,unitDir]
        simp [zero _ hm e,unitDir,e]
      exact Bool.false_ne_true ((rest i ht (fun e => ju (e ▸ hu)) (fun e => tu (e ▸ hu))).symm.trans
        ((congrFun eq i).trans ho))
    have h := nodup_length_le145 _ _ hi.normal.Renodup sub
    simp only [List.length_append,List.length_cons] at h
    omega
  have sub (t) (ht : t ∈ σ.Re) : t ∈ U ++ σ.Fp := by
    by_cases e : t ∈ U
    · exact List.mem_append_left _ e
    have : t ∈ W := Classical.byContradiction fun hn => hx ⟨t,ht,e,hn⟩
    exact List.mem_append_right _ (List.mem_of_mem_erase this)
  simpa using nodup_length_le145 _ _ hi.normal.Renodup sub

#print axioms length_of_forms
#print axioms flip_bound

end KnuthChart

namespace KnuthNet.Extra

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {q i j : Nat} {l : Sig}
  (h : Extra σ n a q l)
include h

theorem no_affine : ¬Affine σ.Dom (target σ) := by
  rintro ⟨f,hf,hs⟩
  obtain ⟨b,hb⟩ := ((output h.grant.inst).symm.trans hs).phase
  have := affine_q37 σ h.inst (outAffine_of_linear11 hf b (fun x hx =>
    (hb x hx).trans (Bool.xor_comm _ _)))
  have hp := h.phi
  unfold phi11 at hp
  omega

theorem nonempty : ∃ j, j ∈ (n.X.erase q).map a := by
  apply Classical.byContradiction
  intro hn
  apply h.no_affine
  refine ⟨l,h.linear,(unary_same h.varies ?_).trans h.value⟩
  intro x hx y hy he
  apply h.opt.run.agree hx hy
  intro t ht
  by_cases e : t = q
  · subst t;exact he
  exact False.elim (hn ⟨a t,List.mem_map_of_mem ((List.mem_erase_of_ne e).mpr ht)⟩)

theorem port_count : ((n.X.erase q).map a).length + 1 = n.X.length := by
  have := List.length_pos_of_mem h.input
  rw [List.length_map,List.length_erase_of_mem h.input]
  omega

theorem controls : Controls σ (l :: ((n.X.erase q).map a).map coord) := by
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.linear
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact coordinateEvaluation_boolLinear _
  intro z hz he x hx
  have hy := dom_translate hx hz
  apply h.opt.run.agree hx hy
  intro t ht
  by_cases e : t = q
  · subst t
    apply h.value.agree hx hy
    rw [h.linear.map_xor,he l List.mem_cons_self,Bool.xor_false]
  have hw := (List.mem_erase_of_ne e).mpr ht
  have eq : z (a t) = false := he _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (List.mem_map_of_mem hw)))
  exact (h.reads t hw).2.agree hx hy (by simp [coord,xorDir,eq])

theorem budget : 2 * n.X.length + n.surplus + 8 ≤ phi11 σ := by
  have := h.bad
  have := h.opt.run.surplus h.basic
  omega

theorem index : σ.Re.length + 4 ≤ 2 * σ.Fp.length := by
  let U := (n.X.erase q).map a
  let L := l :: U.map coord
  have c : Controls σ L := h.controls
  have eq : U.length + 1 = n.X.length := h.port_count
  have len : L.length = n.X.length := by simp [L,eq]
  obtain ⟨t,ht⟩ := h.nonempty
  have hp := h.budget
  rw [phi11,h.inst.noAux] at hp
  suffices hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length by
    have := c.rank h.inst hk (.inr ⟨_,h.real ht,List.mem_cons_of_mem _ (List.mem_map_of_mem ht)⟩)
    omega
  apply Classical.byContradiction
  intro hk
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ σ.Re, u ∉ U := by
    apply Classical.byContradiction
    intro hn
    have := nodup_length_le145 _ U h.inst.normal.Renodup (fun i hi =>
      Classical.byContradiction fun e => hn ⟨i,hi,e⟩)
    omega
  have bound : σ.Fp.length ≤ (coord u :: L).length := by
    apply length_of_forms h.grant.inst _ (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact coordinateEvaluation_boolLinear _
      exact c.linear _ hf)
    intro z hz zero
    have per := c.period z hz (fun f hf => zero _ (List.mem_cons_of_mem _ hf))
    have zu : z u = false := zero _ List.mem_cons_self
    have rest (i) (hi : i ∈ U) : z i = false :=
      zero _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi)))
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv,zv⟩ := hz.nonzero h.grant.inst ne
    have nv : v ∉ U := fun e => Bool.false_ne_true ((rest _ e).symm.trans zv)
    have rv := real_of_mem h.inst (h.inst.normal.pivotsSub _ hv)
    have flip (i) (hi : i ∈ σ.Re) (ni : i ∉ U) (j) (hj : j ∈ σ.Re) (nj : j ∉ U)
        (ij : i ≠ j) : FlipPair σ i j := by
      by_cases ze : z i = z j
      · obtain ⟨k,hk',nk,nz⟩ : ∃ k ∈ σ.Re, k ∉ U ∧ z i ≠ z k := by
          by_cases e : z i = z u
          · exact ⟨v,rv,nv,by simp [e,zu,zv]⟩
          exact ⟨u,hu,nu,e⟩
        have nz' : z j ≠ z k := ze ▸ nz
        exact (h.uniform hz per hi hk' ni nk nz).join (h.uniform hz per hj hk' nj nk nz')
          hi hj ij (fun e => nz (congrArg _ e)) (fun e => nz' (congrArg _ e))
      exact h.uniform hz per hi hj ni nj ze
    have := flip_bound h.inst (h.real ht) ht flip
    change σ.Re.length ≤ U.length + σ.Fp.length at this
    omega
  rw [List.length_cons] at bound
  omega

theorem length : σ.Fp.length ≤ n.X.length := by
  obtain ⟨t,ht⟩ := h.nonempty
  have := h.controls.rank h.inst (by have := h.index; omega)
    (.inr ⟨_,h.real ht,List.mem_cons_of_mem _ (List.mem_map_of_mem ht)⟩)
  rwa [List.length_cons,List.length_map,h.port_count] at this

theorem large : 16 ≤ phi11 σ := by
  have := h.budget
  have := h.length
  have := phi_le h.grant.inst
  omega

#print axioms index
#print axioms length

end KnuthNet.Extra
