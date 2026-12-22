import KnuthConjecture.Network.MaxInputs

set_option autoImplicit false

/-! # The cost of a section is independent of the order of its equations -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {q i p : Nat} {l : Sig} {W V : List Nat} {A B : Prop}

theorem distinct_real (hi : Inst11 σ) : DistinctOn (Shift σ) σ.Re := by
  constructor
  · intro l hl
    obtain ⟨p,hp,e⟩ := hi.nonzero l (hi.pre.realSub _ hl)
    exact ⟨_,generator _ hp,e⟩
  intro l hl t ht ne
  obtain ⟨p,hp,e⟩ := hi.distinct _ (hi.pre.realSub _ hl) _ (hi.pre.realSub _ ht) ne
  exact ⟨_,generator _ hp,e⟩

theorem score_match (hi : Inst11 τ) (he : ∀ x, τ.Dom x → score τ x % 3 = score ρ x % 3)
    (hu : i ∈ τ.Re) : ∃ j ∈ ρ.Re, Same τ.Dom (coord i) (coord j) := by
  let m (j) : Mode := (-term ρ τ.x0 j,[j])
  have eq (z) : spectrumAt (ρ.Re.map m) z = -(ρ.Re.map (term ρ (xorDir τ.x0 z))).sum := by
    have hm (j) : rootSign (m j) z = -1 * term ρ (xorDir τ.x0 z) j := by
      simp [rootSign,m,term,signBit,parityOver,xorDir,signZ_xor,Int.neg_mul,Int.mul_assoc]
    simp only [spectrumAt,total,List.map_map,Function.comp_def,hm,sum_map_mul_left_int]
    simp
  obtain ⟨l,hl,e⟩ := match_sign (M := 3) (.inl rfl) (k := 1) (by decide)
    (Shift.origin τ) (fun _ x _ y => Shift.add x y) hi.pre.Renodup (distinct_real hi) hu
    τ.sign τ.x0 (L := ρ.Re.map m) (bias τ - bias ρ) (by
      intro z hz
      have hh := he _ (dom_translate (base τ) hz)
      rw [eq,Int.one_mul]
      change (bias τ - bias ρ + (τ.Re.map (term τ (xorDir τ.x0 z))).sum +
        -(ρ.Re.map (term ρ (xorDir τ.x0 z))).sum) % 3 = 0
      unfold score at hh
      omega)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact ⟨j,hj,same_dir (fun _ hz => by simpa [m,parityOver] using e _ hz)⟩

private theorem names_le (hi : Inst11 τ) (nd : V.Nodup) (sub : V ⊆ τ.S)
    (eq : ∀ i ∈ V, ∃ j ∈ W, Same τ.Dom (coord i) (coord j)) :
    V.length ≤ W.length := by
  classical
  let f (i) := if h : i ∈ V then Classical.choose (eq i h) else 0
  have hf i (h : i ∈ V) : f i ∈ W ∧ Same τ.Dom (coord i) (coord (f i)) := by
    simp only [f,dite_eq_left h]; exact Classical.choose_spec (eq i h)
  have hn := nodup_map_on_gen145 f V nd (by
    intro i e j d h
    have same := (hf _ e).2
    rw [h] at same
    exact (same.trans (hf _ d).2.symm).name hi (sub e) (sub d))
  have hs : V.map f ⊆ W := by
    intro i he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact (hf j hj).1
  simpa using nodup_length_le145 _ _ hn hs

private theorem projected_sizes (hi : Inst11 σ) (h : X11.Trail A σ τ) (k : X11.Trail B σ ρ)
    (dom : ∀ x, τ.Dom x → ρ.Dom x) :
    τ.S.length ≤ ρ.S.length ∧ τ.Re.length ≤ ρ.Re.length := by
  have ht := (h.sub hi).inst
  refine ⟨names_le ht ht.pre.Snodup (List.Subset.refl _) ?_,
    names_le ht ht.pre.Renodup (fun _ e => ht.pre.realSub _ e)
      (fun _ e => score_match ht (fun x hx =>
        (h.score hi hx).trans (k.score hi (dom x hx)).symm) e)⟩
  intro i e
  have ha : Atom σ (coord i) := atom_iff.mpr (.inr ⟨_,h.subset e,Same.refl _ _⟩)
  rcases atom_iff.mp ((k.sub hi).atoms _ ha) with hf | ⟨l,hl,eq⟩
  · exact (varying_coord ht e (hf.restrict dom)).elim
  exact ⟨_,hl,eq.restrict dom⟩

theorem trail_price (hi : Inst11 σ) (h : X11.Trail A σ τ) (k : X11.Trail B σ ρ)
    (dom : ∀ x, τ.Dom x ↔ ρ.Dom x) (dim : τ.Fp.length = ρ.Fp.length) :
    phi11 τ = phi11 ρ := by
  obtain ⟨a,b⟩ := projected_sizes hi h k (fun _ => (dom _).mp)
  obtain ⟨c,d⟩ := projected_sizes hi k h (fun _ => (dom _).mpr)
  rw [phi11,phi11,aux145,aux145,dim,Nat.le_antisymm a c,Nat.le_antisymm b d]

/-! ## Comparing the costs of two independent equations in either order -/

/-- The extra term is zero when the primary is cancelled on the
section. This also handles a coordinate that changes representative. -/
theorem swap_price (hi : Inst11 σ) (hl : BoolLinearForm l) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) (hu : i ∈ σ.S) (hq : q ∈ σ.Fp) (hq' : σ.dir q i = true)
    (b : Bool) (C : Bool → Int)
    (low : ∀ d, let τ := cut11 σ (input11 i) q d
      ∃ r ∈ τ.Fp, l (τ.dir r) = true ∧ C d ≤ cost11 σ (input11 i) q d + cost11 τ l r b) :
    let τ := cut11 σ l p b
    ∃ j ∈ τ.S, Same τ.Dom (coord i) (coord j) ∧
      C false + C true ≤ 2 * cost11 σ l p b + (if j ∈ τ.Re then 8 else 0) := by
  intro τ
  let L d := cut11 σ (input11 i) q d
  have ha : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear _
  have sub := X11.netCutSub hi hl hp ho b
  have ht : Inst11 τ := sub.inst
  have vary : ¬Fixed τ.Dom (coord i) := by
    rintro ⟨d,hd⟩
    obtain ⟨r,hr,hv,_⟩ := low (!d)
    have mem := (cut_dom11 (cut_inst11 hi (input11 i) hq (!d)) hl hr hv b _).mp
      (base (cut11 (L (!d)) l r b))
    obtain ⟨hx,he⟩ := (cut_dom11 hi ha hq hq' (!d) _).mp mem.1
    have := hd _ ((cut_dom11 hi hl hp ho b _).mpr ⟨hx,mem.2⟩)
    exact (show ∀ x : Bool, (!x) ≠ x by decide) d (he.symm.trans this)
  obtain ⟨j,hj,e⟩ := (atom_iff.mp (sub.atoms _ (atom_iff.mpr (Or.inr
    ⟨_,hu,Same.refl _ (coord i)⟩)))).resolve_left vary
  obtain ⟨c,hc⟩ := e.phase
  obtain ⟨w,hw,hw'⟩ := ht.nonzero _ hj
  have hlin : BoolLinearForm (input11 j) := coordinateEvaluation_boolLinear _
  have le (d) : C d ≤ cost11 σ l p b + cost11 τ (input11 j) w (xor c d) := by
    obtain ⟨r,hr,hv,fee⟩ := low d
    have hL : Inst11 (L d) := cut_inst11 hi _ hq d
    have left := (X11.Trail.one hi ha hq hq' d).trans (X11.Trail.one hL hl hr hv b)
    have right := (X11.Trail.one hi hl hp ho b).trans (X11.Trail.one ht hlin hw hw' (xor c d))
    have same := trail_price hi left right (by
      intro x
      rw [cut_dom11 hL hl hr hv,cut_dom11 ht hlin hw hw',cut_dom11 hi ha hq hq',
        cut_dom11 hi hl hp ho]
      constructor
      · rintro ⟨⟨hx,eq⟩,eb⟩
        have h := hc x ((cut_dom11 hi hl hp ho b _).mpr ⟨hx,eb⟩)
        refine ⟨⟨hx,eb⟩,?_⟩
        change x i = d at eq
        change x i = xor c (x j) at h
        rw [← eq,h,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor];rfl
      rintro ⟨⟨hx,eb⟩,eq⟩
      have h := hc x ((cut_dom11 hi hl hp ho b _).mpr ⟨hx,eb⟩)
      change x i = xor c (x j) at h
      change x j = xor c d at eq
      refine ⟨⟨hx,?_⟩,eb⟩
      rw [eq,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at h
      exact h) (by
        have := cut_dim11 l hr b
        have := cut_dim11 (input11 i) hq d
        have := cut_dim11 l hp b
        have := cut_dim11 (input11 j) hw (xor c d)
        unfold τ L at *
        omega)
    unfold cost11 at fee ⊢
    unfold τ L at *
    omega
  refine ⟨j,hj,e,?_⟩
  have sum := cost_input11 ht hj hw hw' c
  have lt := le true
  have lf := le false
  rw [Bool.xor_true] at lt
  rw [Bool.xor_false] at lf
  omega

end KnuthChart
