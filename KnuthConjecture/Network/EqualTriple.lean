import KnuthConjecture.Network.Relist

set_option autoImplicit false

/-! # Removing a triple whose signs can be made equal

Two independent pair flips give a section of codimension two.
The other names retain their directions. If they determine the
product of the triple, they give coordinates on the section.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ ρ : State145} {W : List Nat} {l : Signal11} {u i j : Nat} {b : Bool}

theorem Shift.pivot {z : Bits} (hz : Shift σ z) (hl : BoolLinearForm l) (he : l z = true) :
    ∃ p ∈ σ.Fp, l (σ.dir p) = true := by
  apply Classical.byContradiction
  intro hn
  exact Bool.false_ne_true ((hz.preserved hl fun p hp =>
    Bool.eq_false_iff.mpr fun e => hn ⟨p,hp,e⟩).symm.trans he)

theorem impose (hi : Inst11 σ) {z : Bits} (hz : Shift σ z) (hl : BoolLinearForm l)
    (he : l z = true) (b : Bool) :
    ∃ τ, Inst11 τ ∧ τ.Fp.length + 1 = σ.Fp.length ∧
      (∀ x, τ.Dom x ↔ σ.Dom x ∧ l x = b) ∧ (∀ w, Shift τ w ↔ Shift σ w ∧ l w = false) := by
  obtain ⟨p,hp,ho⟩ := hz.pivot hl he
  let τ := cut11 σ l p b
  have hd := cut_dom11 hi hl hp ho b
  refine ⟨τ,cut_inst11 hi _ hp b,cut_dim11 l hp b,hd,fun w => ⟨fun hw => ?_,
    fun h => h.1.restrict hi hl hp ho b h.2⟩⟩
  refine ⟨hw.lift fun x hx => ((hd x).mp hx).1,?_⟩
  have := ((hd _).mp (dom_translate (base τ) hw)).2
  rw [hl.map_xor,((hd _).mp (base τ)).2] at this
  cases b <;> simpa using this

structure EqualTriple (σ τ : State145) (W : List Nat) (u i j : Nat) : Prop where
  clean : Inst37 τ
  real : τ.Re = W
  rank : τ.Fp.length + 2 = σ.Fp.length
  price : phi11 τ = phi11 σ - 6
  dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = signBit σ x u ∧
    signBit σ x j = signBit σ x u
  answer : ∀ x, τ.Dom x → target τ x = target σ x
  signs : τ.sign = σ.sign
  constant : bias τ % 3 = bias σ % 3
  extend : ∀ z, Shift σ z → ∃ w, Shift τ w ∧ ∀ t ∈ W, w t = z t

namespace Mobile

private theorem planes (h : Mobile σ l u i j) (hi : Inst37 σ) :
    ∃ τ, Inst11 τ ∧ τ.Fp.length + 2 = σ.Fp.length ∧
      (∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = signBit σ x u ∧
        signBit σ x j = signBit σ x u) ∧
      (∀ w, Shift τ w ↔ Shift σ w ∧ w i = w u ∧ w j = w u) := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  obtain ⟨h0,h1,h2⟩ := h.real
  obtain ⟨e0,e1,e2⟩ := h.distinct
  have ea := ha.rest _ h2 e2.symm e1
  have eb := hb.rest _ h1 e2 e0
  obtain ⟨η,he,hf,hd,hs⟩ := impose (inst11_of_inst37 hi) hb.shift
    (boolLinear_pair114 i u) (by simp [eb,hb.second]) (xor (σ.sign i) (σ.sign u))
  have hak := (hs a).mpr ⟨ha.shift,by simp [ha.first,ha.second]⟩
  obtain ⟨τ,ht,hf',hd',hs'⟩ := impose he hak
    (boolLinear_pair114 j u) (by simp [ea,ha.second]) (xor (σ.sign j) (σ.sign u))
  refine ⟨τ,ht,by omega,?_,?_⟩
  · intro x
    rw [hd',hd,and_assoc]
    have eq (s t a b : Bool) : xor a b = xor s t ↔ xor s a = xor t b := by decide +revert
    rw [eq,eq (σ.sign j)]
    rfl
  intro w
  rw [hs',hs,and_assoc]
  simp

private theorem extend (h : Mobile σ l u i j)
    (hs : ∀ w, Shift τ w ↔ Shift σ w ∧ w i = w u ∧ w j = w u)
    (hw : σ.Re.Perm (u::i::j::W)) (hi : Inst37 σ) (z : Bits) (hz : Shift σ z) :
    ∃ w, Shift τ w ∧ ∀ t ∈ W, w t = z t := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  obtain ⟨h0,h1,h2⟩ := h.real
  obtain ⟨e0,e1,e2⟩ := h.distinct
  have ea := ha.rest _ h2 e2.symm e1
  have eb := hb.rest _ h1 e2 e0
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have other (t) (ht : t ∈ W) : a t = false ∧ b t = false := by
    have hm : t ∈ σ.Re := hw.mem_iff.mpr (by simp [ht])
    have eu : t ≠ u := fun e => hn.1.2.2 (e ▸ ht)
    exact ⟨ha.rest _ hm (fun e => hn.2.1.2 (e ▸ ht)) eu,
      hb.rest _ hm (fun e => hn.2.2.1 (e ▸ ht)) eu⟩
  by_cases ei : z i = z u
  · by_cases ej : z j = z u
    · exact ⟨z,(hs z).mpr ⟨hz,ei,ej⟩,fun _ _ => rfl⟩
    refine ⟨_,(hs _).mpr ⟨hz.add ha.shift,?_,?_⟩,fun t ht => by simp [xorDir,(other t ht).1]⟩
    · simp [xorDir,ei,ha.first,ha.second]
    simp [xorDir,Bool.eq_not_of_ne ej,ea,ha.second]
  by_cases ej : z j = z u
  · refine ⟨_,(hs _).mpr ⟨hz.add hb.shift,?_,?_⟩,fun t ht => by simp [xorDir,(other t ht).2]⟩
    · simp [xorDir,Bool.eq_not_of_ne ei,eb,hb.second]
    simp [xorDir,ej,hb.first,hb.second]
  refine ⟨_,(hs _).mpr ⟨(hz.add ha.shift).add hb.shift,?_,?_⟩,
    fun t ht => by simp [xorDir,(other t ht).1,(other t ht).2]⟩
  · simp [xorDir,Bool.eq_not_of_ne ei,ha.first,eb,ha.second,hb.second]
  simp [xorDir,Bool.eq_not_of_ne ej,ea,hb.first,ha.second,hb.second]

theorem equalize (h : Mobile σ l u i j) (hi : Inst37 σ) (hp : 16 < phi11 σ)
    (hw : σ.Re.Perm (u::i::j::W))
    (hf : ∀ z, Shift σ z → (∀ t ∈ W, z t = false) → xor (z i) (z j) = z u) :
    ∃ τ, EqualTriple σ τ W u i j := by
  obtain ⟨η,he,hd,hx,hs⟩ := h.planes hi
  have sub (t) (ht : t ∈ W) : t ∈ σ.S := hi.normal.realSub t (hw.mem_iff.mpr (by simp [ht]))
  have hσ := inst11_of_inst37 hi
  have hc : Coordinates η W := by
    have nd := hw.nodup_iff.mp hi.normal.Renodup
    simp only [List.nodup_cons] at nd
    refine ⟨nd.2.2.2,?_,?_,?_⟩
    · intro z hz ho
      obtain ⟨hz',ea,eb⟩ := (hs z).mp hz
      have ez := hf z hz' ho
      rw [ea,eb,Bool.xor_self] at ez
      apply Classical.byContradiction
      intro hn
      obtain ⟨p,hp',he'⟩ := hz'.nonzero hσ hn
      have := hw.mem_iff.mp (real_of_mem hi (hi.normal.pivotsSub _ hp'))
      simp only [List.mem_cons] at this
      apply Bool.false_ne_true
      refine Eq.trans ?_ he'
      rcases this with rfl | rfl | rfl | hm
      · exact ez
      · exact ez.trans ea.symm
      · exact ez.trans eb.symm
      exact (ho _ hm).symm
    · intro t ht
      obtain ⟨p,hp',h₁⟩ := hσ.nonzero t (sub _ ht)
      obtain ⟨w,hw',eq⟩ := h.extend hs hw hi _ (generator σ hp')
      exact ⟨_,hw',(eq _ ht).trans h₁⟩
    intro t ht r hr hn
    obtain ⟨p,hp',h₁⟩ := hσ.distinct t (sub _ ht) r (sub _ hr) hn
    obtain ⟨w,hw',eq⟩ := h.extend hs hw hi _ (generator σ hp')
    exact ⟨_,hw',by rw [eq _ ht,eq _ hr]; exact h₁⟩
  obtain ⟨τ,ht⟩ := hc.present he σ.sign (bias σ)
  have hc' : phi11 τ = phi11 σ - 6 := by
    rw [ht.phi,phi11,hi.noAux,hw.length_eq]
    simp only [List.length_cons]
    omega
  have dom (x) := (ht.points x).trans (hx x)
  refine ⟨τ,ht.clean (by omega),ht.real,by rw [ht.rank]; exact hd,hc',dom,?_,ht.signs,ht.constant,fun z hz => ?_⟩
  case refine_2 =>
    obtain ⟨w,hw',eq⟩ := h.extend hs hw hi z hz
    exact ⟨_,ht.shift.mpr hw',eq⟩
  intro x hm
  obtain ⟨_,ei,ej⟩ := (dom _).mp hm
  apply Bool.eq_iff_iff.mpr
  rw [ht.test,target_iff hσ,sum_map_perm_int145 _ hw]
  change (bias σ + (W.map (term σ x)).sum) % 3 = 0 ↔ _
  have ei' : term σ x i = term σ x u := congrArg signZ ei
  have ej' : term σ x j = term σ x u := congrArg signZ ej
  simp only [List.map_cons,List.sum_cons,ei',ej']
  omega

end Mobile

theorem Face.equalize (h : Face σ τ l b) (hp : 16 < phi11 σ) (hg : Direct τ u i j)
    (hw : σ.Re.Perm (u::i::j::W))
    (hl : ∀ z, Shift σ z → (∀ t ∈ W, z t = false) → l z = false) :
    ∃ ρ, EqualTriple σ ρ W u i j := by
  apply (h.mobile hg).equalize h.inst hp hw
  intro z hz ho
  exact hg.rel.pair.dir (coordinateEvaluation_boolLinear _) (h.on_plane hz (hl _ hz ho))

#print axioms Face.equalize

end KnuthChart
