import KnuthConjecture.Network.SignFaces

set_option autoImplicit false

/-! # Relations among the real coordinates -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {L : List Nat} {i j : Nat} {z : Bits}

/-- A linear relation is a subset of real names with zero direction sum. -/
structure Relates (σ : State145) (L : List Nat) : Prop where
  nd : L.Nodup
  real : ∀ i ∈ L, i ∈ σ.Re
  zero : ∀ p ∈ σ.Fp, parityOver L (σ.dir p) = false

theorem Relates.direction (h : Relates σ L)
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) :
    parityOver L z = false := by
  obtain ⟨v, hv⟩ := hz
  have he : z = spanShift (chartDirs σ.Fp σ.dir) v := by funext t; simp [hv]
  rw [he]
  apply linearForm_spanShift (parityOver_boolLinear L) _ _ v
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact h.zero q hq

theorem Relates.fixed (h : Relates σ L) : Fixed σ.Dom (parityOver L) := by
  apply Fixed.of_eq
  intro x hx y hy
  exact bxor_false145 ((parityOver_boolLinear L).map_xor x y |>.symm.trans
    (h.direction (difference_direction hx hy)))

theorem Relates.perm (h : Relates σ L) {K : List Nat} (e : L.Perm K) : Relates σ K :=
  ⟨e.nodup_iff.mp h.nd, fun i hi => h.real i (e.mem_iff.mpr hi),
    fun p hp => (par_perm e.symm _).trans (h.zero p hp)⟩

/-- A nonpivot is the sum of the pivots whose directions change it. -/
theorem real_dependency (hi : Inst37 σ) (hl : σ.Fp.length < σ.Re.length) :
    ∃ L, Relates σ L ∧ L ≠ [] := by
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ σ.Re, t ∉ σ.Fp := by
    apply Classical.byContradiction
    intro hn
    exact (Nat.not_le_of_lt hl) (nodup_length_le145 _ _ hi.normal.Renodup (fun q hq =>
      Classical.byContradiction fun e => hn ⟨q, hq, e⟩))
  let B := σ.Fp.filter (fun q => σ.dir q t)
  have hnd := hi.normal.chart.nodup.filter (fun q => σ.dir q t)
  have mem (q) (hq : q ∈ B) := (List.mem_filter.mp hq).1
  refine ⟨t :: B, ⟨List.nodup_cons.mpr ⟨fun h => hu (mem _ h), hnd⟩, ?_, ?_⟩, by simp⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ht
    exact real_of_mem hi (hi.normal.pivotsSub _ (mem _ hj))
  intro p hp
  change xor (σ.dir p t) (parityOver B (σ.dir p)) = false
  rw [par_congr (fun q hq => hi.normal.chart.coordinate p hp q (mem q hq)), count_unit]
  cases he : σ.dir p t with
  | true => rw [count_once hnd (List.mem_filter.mpr ⟨hp, he⟩)]; rfl
  | false =>
    rw [List.count_eq_zero.mpr (fun (hm : p ∈ B) => Bool.false_ne_true
      (he.symm.trans (List.mem_filter.mp hm).2))]
    rfl

theorem Relates.four_le (h : Relates σ L) (hi : Inst37 σ) (ht : TriangleFree σ)
    (hne : L ≠ []) : 4 ≤ L.length := by
  match L with
  | [] => contradiction
  | [i] =>
    obtain ⟨p, hp, he⟩ := hi.normal.nonzero i (hi.normal.realSub i (h.real _ (by simp)))
    have eq := h.zero p hp
    simp [parityOver, he] at eq
  | [i, j] =>
    have hne : i ≠ j := by simpa using h.nd
    obtain ⟨p, hp, he⟩ := (inst11_of_inst37 hi).distinct i
      (hi.normal.realSub i (h.real _ (by simp))) j (hi.normal.realSub j (h.real _ (by simp))) hne
    exact (he (bxor_false145 (by simpa [parityOver] using h.zero p hp))).elim
  | [i, j, k] =>
    obtain ⟨p, hp, he⟩ := ht i (h.real _ (by simp)) j (h.real _ (by simp)) k (h.real _ (by simp))
    have hz := h.zero p hp
    change xor (σ.dir p i) (xor (σ.dir p j) (xor (σ.dir p k) false)) = false at hz
    rw [Bool.xor_false, ← Bool.xor_assoc] at hz
    exact (he (bxor_false145 hz)).elim
  | _ :: _ :: _ :: _ :: _ => simp

theorem Relates.parity_of_flip (h : Relates σ L)
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hi : z i = false) (hf : ∀ k ∈ σ.Re, k ≠ i → z k = true) :
    i ∈ L ↔ L.length % 2 = 1 := by
  have eq := h.direction hz
  have he : parityOver L z = parityOver L (xorDir (fun _ => true) (unitDir i)) := by
    apply par_congr
    intro k hk
    by_cases hki : k = i
    · simp [hki, hi, xorDir, unitDir_self]
    simp [hf k (h.real _ hk) hki, xorDir, unitDir_ne i k (Ne.symm hki)]
  rw [he, (parityOver_boolLinear L).map_xor, count_unit, parityOver_filter145] at eq
  have hh := bxor_false145 eq
  rw [List.filter_eq_self.mpr (by simp)] at hh
  by_cases hm : i ∈ L
  · simpa [count_once h.nd hm, hm] using hh.symm
  simpa [List.count_eq_zero.mpr hm, hm] using hh.symm

/-- Two distinct four-sign flips on a triangle-free five-sign list
    force the relation to contain all five signs. -/
theorem five_relation (hi : Inst37 σ) (ht : TriangleFree σ)
    (hr : σ.Fp.length = 4) (hm : σ.Re.length = 5) (hi' : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hne : i ≠ j)
    (hf : ∀ u, u = i ∨ u = j →
      ∃ z, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z ∧ z u = false ∧
        ∀ k ∈ σ.Re, k ≠ u → z k = true) : Relates σ σ.Re := by
  obtain ⟨L, h, hne'⟩ := real_dependency hi (by omega)
  have h4 := h.four_le hi ht hne'
  apply h.perm
  apply perm_of_nodup_subset145 _ _ h.nd h.real
  apply Nat.le_of_not_gt
  intro hn
  have miss (u) (hu : u = i ∨ u = j) : u ∉ L := by
    obtain ⟨z, hz, he, hf'⟩ := hf u hu
    rw [h.parity_of_flip hz he hf']
    omega
  have sub : ∀ k ∈ L, k ∈ (σ.Re.erase i).erase j := fun k hk =>
    (List.mem_erase_of_ne (fun (e : k = j) => miss j (.inr rfl) (e ▸ hk))).mpr
      ((List.mem_erase_of_ne (fun (e : k = i) => miss i (.inl rfl) (e ▸ hk))).mpr (h.real k hk))
  have := nodup_length_le145 _ _ h.nd sub
  rw [List.length_erase_of_mem ((List.mem_erase_of_ne hne.symm).mpr hj),
    List.length_erase_of_mem hi'] at this
  omega

#print axioms real_dependency
#print axioms five_relation

end KnuthChart
