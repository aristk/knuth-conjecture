import KnuthConjecture.Network.ThreeDirect

set_option autoImplicit false

/-! # Testing a pair on both sides of a restriction

Two disjoint direct triangles provide an exterior sum which can
take at least two residues. This makes a simultaneous change of
any two equal signs in the first triangle visible at the output
for a suitable choice of the outside signs.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet

structure Motion (σ : State145) (l : Signal11) (i j : Nat) (z : Bits) : Prop where
  shift : Shift σ z
  fixed : l z = false
  first : z i = true
  second : z j = true
  rest : ∀ t ∈ σ.Re, t ≠ i → t ≠ j → z t = false

structure Mobile (σ : State145) (l : Signal11) (u i j : Nat) : Prop where
  real : u ∈ σ.Re ∧ i ∈ σ.Re ∧ j ∈ σ.Re
  distinct : i ≠ u ∧ j ≠ u ∧ i ≠ j
  left : ∃ z, Motion σ l i u z
  right : ∃ z, Motion σ l j u z

variable {σ : State145} {l : Signal11} {i j u v r s t p : Nat} {x y z w : Bits} {b : Bool}

theorem Motion.swap (h : Motion σ l i j z) : Motion σ l j i z :=
  ⟨h.shift,h.fixed,h.second,h.first,fun t ht hi hj => h.rest t ht hj hi⟩

theorem Mobile.swap (h : Mobile σ l u i j) : Mobile σ l u j i :=
  ⟨⟨h.real.1,h.real.2.symm⟩,⟨h.distinct.2.1,h.distinct.1,h.distinct.2.2.symm⟩,h.right,h.left⟩

theorem Mobile.turn (h : Mobile σ l u i j) (hl : BoolLinearForm l) : Mobile σ l i u j := by
  obtain ⟨x,hx⟩ := h.left
  obtain ⟨y,hy⟩ := h.right
  obtain ⟨hu,hi,hj⟩ := h.real
  obtain ⟨a,b,c⟩ := h.distinct
  refine ⟨⟨hi,hu,hj⟩,⟨a.symm,c.symm,b.symm⟩,⟨_,hx.swap⟩,_,hx.shift.add hy.shift,
    by rw [hl.map_xor,hx.fixed,hy.fixed]; rfl,?_,?_,?_⟩
  · simp [xorDir,hx.rest _ hj c.symm b,hy.first]
  · simp [xorDir,hx.first,hy.rest _ hi c a]
  intro k hk he he'
  by_cases e : k = u
  · simp [xorDir,e,hx.second,hy.second]
  simp [xorDir,hx.rest _ hk he' e,hy.rest _ hk he e]

theorem Motion.translate (h : Motion σ l i j z) (hl : BoolLinearForm l) (hx : σ.Dom x)
    (he : l x = b) : σ.Dom (xorDir x z) ∧ l (xorDir x z) = b :=
  ⟨dom_translate hx h.shift,by rw [hl.map_xor,he,h.fixed,Bool.xor_false]⟩

theorem Mobile.align (h : Mobile σ l u i j) (hl : BoolLinearForm l) (hx : σ.Dom x)
    (he : l x = b) :
    ∃ y, σ.Dom y ∧ l y = b ∧ signBit σ y j = signBit σ y u ∧
      ∀ k ∈ σ.Re, k ≠ i → k ≠ u → signBit σ y k = signBit σ x k := by
  by_cases eq : signBit σ x j = signBit σ x u
  · exact ⟨_,hx,he,eq,fun _ _ _ _ => rfl⟩
  obtain ⟨z,hz⟩ := h.left
  obtain ⟨hy,hy'⟩ := hz.translate hl hx he
  have rest (k) (hk : k ∈ σ.Re) (hki : k ≠ i) (hku : k ≠ u) :
      signBit σ (xorDir x z) k = signBit σ x k :=
    (signBit_eq σ k).mpr (by simp [xorDir,hz.rest _ hk hki hku])
  refine ⟨_,hy,hy',?_,rest⟩
  rw [rest _ h.real.2.2 h.distinct.2.2.symm h.distinct.2.1, Bool.eq_not_of_ne eq]
  simp [signBit,xorDir,hz.second]

private def total (σ : State145) (x : Bits) := bias σ + (σ.Re.map (term σ x)).sum

private theorem Motion.sum (h : Motion σ l i j z) (hi : Inst37 σ)
    (ha : i ∈ σ.Re) (hb : j ∈ σ.Re) (hne : i ≠ j) (he : signBit σ x i = signBit σ x j) :
    total σ (xorDir x z) = total σ x - 4 * signZ (signBit σ x i) := by
  let L := (σ.Re.erase i).erase j
  have perm : σ.Re.Perm (i :: j :: L) := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr hb)).cons _)
  have hm : L.map (term σ (xorDir x z)) = L.map (term σ x) := by
    apply List.map_congr_left
    intro k hk
    obtain ⟨hkj,hk⟩ := (hi.normal.Renodup.erase i).mem_erase_iff.mp hk
    obtain ⟨hki,hk⟩ := hi.normal.Renodup.mem_erase_iff.mp hk
    simp [term,signBit,xorDir,h.rest _ hk hki hkj]
  have eq (k) (hk : z k = true) : term σ (xorDir x z) k = signZ (!(signBit σ x k)) := by
    simp [term,signBit,xorDir,hk]
  unfold total
  rw [sum_map_perm_int145 (term σ (xorDir x z)) perm,sum_map_perm_int145 (term σ x) perm]
  simp only [List.map_cons,List.sum_cons,hm,eq i h.first,eq j h.second]
  unfold term
  rw [he]
  cases signBit σ x j <;> simp [signZ] <;> omega

/-- Two different residues cannot both be indifferent to the
    same nonzero increment. -/
theorem Motion.test (h : Motion σ l i j z) (hi : Inst37 σ)
    (ha : i ∈ σ.Re) (hb : j ∈ σ.Re) (hne : i ≠ j) (he : signBit σ x i = signBit σ x j)
    (ht : target σ x = target σ (xorDir x z)) :
    total σ x % 3 = (-signZ (signBit σ x i)) % 3 := by
  have hh : total σ x % 3 = 0 ↔ total σ (xorDir x z) % 3 = 0 :=
    (target_iff (inst11_of_inst37 hi) x).symm.trans
      ((Bool.eq_iff_iff.mp ht).trans (target_iff (inst11_of_inst37 hi) _))
  rw [h.sum hi ha hb hne he] at hh
  cases e : signBit σ x i <;> simp [e,signZ] at hh ⊢ <;> omega

theorem Motion.reject (h : Motion σ l i j z) (hi : Inst37 σ)
    (ha : i ∈ σ.Re) (hb : j ∈ σ.Re) (hne : i ≠ j) (he : signBit σ x i = signBit σ x j)
    (ht : target σ x = true) : target σ (xorDir x z) = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  have hh := h.test hi ha hb hne he (ht.trans hn.symm)
  unfold total at hh
  rw [(target_iff (inst11_of_inst37 hi) x).mp ht] at hh
  cases h' : signBit σ x i <;> simp [h',signZ] at hh

/-- The two triples have no common real name. -/
def Apart (u i j v r s : Nat) := ∀ a ∈ [u,i,j], ∀ b ∈ [v,r,s], a ≠ b

theorem Apart.symm (h : Apart u i j v r s) : Apart v r s u i j :=
  fun _ ha _ hb => (h _ hb _ ha).symm

theorem Apart.swap (h : Apart u i j v r s) : Apart u j i v r s :=
  fun a ha => h a (((List.Perm.swap _ _ []).cons u).mem_iff.mp ha)

theorem Apart.turn (h : Apart u i j v r s) : Apart i u j v r s :=
  fun a ha => h a ((List.Perm.swap _ _ [j]).mem_iff.mp ha)

theorem Mobile.visible (h : Mobile σ l u i j) (g : Mobile σ l v r s)
    (hi : Inst37 σ) (hl : BoolLinearForm l) (hd : Apart u i j v r s)
    (hb : ∃ x, σ.Dom x ∧ l x = b) :
    ∃ x z, σ.Dom x ∧ l x = b ∧ Motion σ l j u z ∧ signBit σ x j = signBit σ x u ∧
      target σ x ≠ target σ (xorDir x z) := by
  obtain ⟨x,hx,hb⟩ := hb
  obtain ⟨y,hy,hy',he,_⟩ := h.align hl hx hb
  obtain ⟨a,ha,ha',hf,hr⟩ := g.align hl hy hy'
  have hj := hd j (by simp)
  have hu := hd u (by simp)
  have eq : signBit σ a j = signBit σ a u := by
    rw [hr j h.real.2.2 (hj r (by simp)) (hj v (by simp)),
      hr u h.real.1 (hu r (by simp)) (hu v (by simp)),he]
  obtain ⟨z,hz⟩ := h.right
  by_cases ht : target σ a = target σ (xorDir a z)
  · obtain ⟨w,hw⟩ := g.right
    obtain ⟨hb,hb'⟩ := hw.translate hl ha ha'
    have h1 : signBit σ (xorDir a w) j = signBit σ a j := (signBit_eq σ j).mpr (by
      simp [xorDir,hw.rest _ h.real.2.2 (hj s (by simp)) (hj v (by simp))])
    have h2 : signBit σ (xorDir a w) u = signBit σ a u := (signBit_eq σ u).mpr (by
      simp [xorDir,hw.rest _ h.real.1 (hu s (by simp)) (hu v (by simp))])
    have eq' := h1.trans (eq.trans h2.symm)
    refine ⟨_,_,hb,hb',hz,eq',?_⟩
    intro ht'
    have h3 := hz.test hi h.real.2.2 h.real.1 h.distinct.2.1 eq ht
    have h4 := hz.test hi h.real.2.2 h.real.1 h.distinct.2.1 eq' ht'
    rw [h1,hw.sum hi g.real.2.2 g.real.1 g.distinct.2.1 hf] at h4
    cases hs : signBit σ a s <;> simp [hs,signZ] at h4 <;> simp [signZ] at h3 <;> omega
  exact ⟨_,_,ha,ha',hz,eq,ht⟩

#print axioms Mobile.visible


end KnuthChart
