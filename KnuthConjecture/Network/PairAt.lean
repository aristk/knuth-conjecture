import KnuthConjecture.Network.PairPrices

set_option autoImplicit false

/-! # The two members11 of a merging class -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {l : Signal11} {i j k p : Nat} {b : Bool}

structure PairAt (σ : State145) (l : Signal11) (i j : Nat) : Prop where
  left : i ∈ σ.Re
  right : j ∈ σ.Re
  sum : ∀ t ∈ σ.Fp, xor (σ.dir t i) (σ.dir t j) = l (σ.dir t)

theorem same_of_col (hi : Inst11 σ) (he : colEq145 σ.Fp σ.dir i j = true) :
    Same σ.Dom (coord i) (coord j) := by
  apply Same.of_phase (b := xor (σ.x0 i) (σ.x0 j))
  intro x hx
  exact (dom_colEq145 hi.pre.chart hx he).trans (Bool.xor_comm _ _)

namespace PairAt

theorem swap (h : PairAt σ l i j) : PairAt σ l j i :=
  ⟨h.right, h.left, fun _ hq => (Bool.xor_comm _ _).trans (h.sum _ hq)⟩

theorem pivot (h : PairAt σ l i j) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) :
    σ.dir p i ≠ σ.dir p j := bne_iff_ne.mp ((h.sum p hp).trans ho)

theorem ne (h : PairAt σ l i j) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) :
    i ≠ j := fun e => h.pivot hp ho (congrArg _ e)

theorem equal (h : PairAt σ l i j) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) :
    colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i j = true := by
  rw [colEq_true145]
  intro q hq
  have hh := h.sum _ (List.mem_of_mem_erase hq)
  unfold pivotDirection
  split
  · rename_i e
    unfold xorDir
    apply bxor_false145
    rw [xor_exchange, hh, h.sum p hp, e, ho]; rfl
  rename_i e
  exact bxor_false145 (hh.trans (Bool.eq_false_iff.mpr e))

theorem survives11 (h : PairAt σ l i j) (hi : Inst11 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i = false := by
  have he (t) (ht : t ∈ σ.Fp.erase p) :
      pivotDirection l σ.dir p t = pivotDirection (xor11 i j) σ.dir p t := by
    simp [pivotDirection, xor11, h.sum _ (List.mem_of_mem_erase ht)]
  apply Bool.eq_false_iff.mpr
  intro hz
  have hh := pair_survives11 hi h.left h.right (h.pivot hp ho)
  apply Bool.false_ne_true
  rw [← hh, zeroCol_true145]
  intro q hq
  have hv := (zeroCol_true145 _ _ _).mp hz q hq
  rw [← he q hq]
  exact hv

theorem members11 (h : PairAt σ l i j) (hi : Inst11 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) (b : Bool) :
    let P := sect145 σ l p b
    let k := rep145 P i
    k ∈ reps145 P ∧ rep145 P j = k ∧ (mem145 P k).length = 2 ∧
      (∀ t ∈ cls145 P k, t = i ∨ t = j) ∧ mcoef145 P k = gam145 P i + gam145 P j := by
  intro P k
  have hi' := h.survives11 hi hp ho
  have hk : k ∈ reps145 P :=
    rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨hi.pre.realSub i h.left, hi'⟩)
  have he : rep145 P j = k :=
    rep_congr145 P (hi.pre.realSub _ h.right) (colEq_symm145 (h.equal hp ho))
  have hm : i ∈ mem145 P k := mem_mem145 P h.left hi'
  have hn : j ∈ mem145 P k := he ▸ mem_mem145 P h.right (h.swap.survives11 hi hp ho)
  have nd : [i,j].Nodup := by simp [h.ne hp ho]
  have sub (t) (ht : t ∈ [i,j]) : t ∈ mem145 P k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    exact ht.elim (fun e => e.symm ▸ hm) (fun e => e.symm ▸ hn)
  have sub' (t) (ht : t ∈ [i,j]) := (mem_cls_of_mem145 P hi.pre.realSub (sub _ ht)).1
  have hw : (cls145 P k).length ≤ 2 :=
    section_cls_le_distinct145 hi.pre hi.distinct l p b k
  have hl := nodup_length_le145 _ _ nd sub
  have hd : (mem145 P k).Nodup := hi.pre.Renodup.filter _
  have hu := nodup_length_le145 _ _ hd
    (fun t ht => (mem_cls_of_mem145 P hi.pre.realSub ht).1)
  have len : (mem145 P k).length = 2 := by simp at hl; omega
  refine ⟨hk, he, len, ?_, ?_⟩
  · intro t ht
    simpa using mem_of_length145 _ _ nd sub' hw t ht
  have hj : j ∈ (mem145 P k).erase i := (List.mem_erase_of_ne (h.ne hp ho).symm).mpr hn
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp
    (by rw [List.length_erase_of_mem hm, len] : ((mem145 P k).erase i).length = 1)
  rw [hu, List.mem_singleton] at hj
  rw [mcoef145, sum_map_erase145 _ _ i hm, hu, ← hj]
  simp

/-- A reversed coordinate doubles its coefficient modulo three, exchanging 1 and 2. -/
theorem gam_phase (s p : Bool) :
    (if p then 2 * (if s then 2 else 1) else (if s then 2 else 1)) % 3 =
      if xor s p then 2 else 1 := by
  by_cases hp : p = true
  · rw [ite_eq_left hp, hp, Bool.xor_true]
    by_cases hs : s = true <;> simp [hs]
  rw [ite_eq_right hp, Bool.eq_false_iff.mpr hp, Bool.xor_false]
  split <;> rfl

private theorem gam_cancel (s t u v w : Bool) :
    ((if xor u w then 2 * (if s then 2 else 1) else (if s then 2 else 1)) +
     (if xor v w then 2 * (if t then 2 else 1) else (if t then 2 else 1))) % 3 = 0 ↔
      xor s u ≠ xor t v := by
  rw [Nat.add_mod, gam_phase, gam_phase, ← Bool.xor_assoc, ← Bool.xor_assoc]
  have cancel (a b : Bool) :
      ((if a then 2 else 1) + (if b then 2 else 1)) % 3 = 0 ↔ a ≠ b := by
    by_cases e : a = b
    · subst a
      split <;> simp
    rw [Bool.eq_not_of_ne e]
    have pair : (if !b then 2 else 1) + (if b then 2 else 1) = 3 := by cases b <;> rfl
    rw [pair]
    simp
  rw [cancel, ne_eq, ne_eq, Bool.xor_left_inj]

theorem cancels11 (h : PairAt σ l i j) (hi : Inst11 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) {x : Bits} (hx : (cut11 σ l p b).Dom x) :
    rep145 (sect145 σ l p b) i ∈ pairZ145 (sect145 σ l p b) ↔
      signBit σ x i ≠ signBit σ x j := by
  let P := sect145 σ l p b
  let k := rep145 P i
  obtain ⟨hk, hj, hl, _, hm⟩ := h.members11 hi hp ho b
  have he : k ∈ pairZ145 P ↔ mcoef145 P k % 3 = 0 := by
    rw [pairZ145, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2.2, fun h => ⟨hk, hl, h⟩⟩
  have ht := cut_inst11 hi l hp b
  have hv : x i = xor (x j) (xor (P.x0 i) (P.x0 j)) :=
    dom_colEq145 ht.pre.chart hx (h.equal hp ho)
  rw [he, hm]
  unfold gam145 kappa145 coeff145
  rw [hj, gam_cancel]
  change xor (σ.sign i) (P.x0 i) ≠ xor (σ.sign j) (P.x0 j) ↔
    xor (σ.sign i) (x i) ≠ xor (σ.sign j) (x j)
  rw [hv]
  generalize σ.sign i = s, σ.sign j = t, P.x0 i = u, P.x0 j = v, x j = w
  revert s t u v w
  decide

theorem of_col11 (hi : Inst11 σ) (ho : l (σ.dir p) = true)
    (hm : i ∈ σ.Re) (hn : j ∈ σ.Re) (he : i ≠ j)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i j = true) :
    PairAt σ l i j := by
  have hp := section_pair_distinct145 hi.distinct
    (hi.pre.realSub i hm) (hi.pre.realSub j hn) he hc
  refine ⟨hm, hn, fun q hq => ?_⟩
  by_cases e : q = p
  · rw [e, ho]; exact bne_iff_ne.mpr hp
  have h := (colEq_true145 _ _ _ _).mp hc q ((List.mem_erase_of_ne e).mpr hq)
  unfold pivotDirection at h
  split at h
  · rename_i hq'
    rw [hq']
    exact bne_iff_ne.mpr fun hh => hp (by simpa [xorDir, hh] using h)
  rename_i hq'
  rw [h, Bool.xor_self, Bool.eq_false_iff.mpr hq']

theorem survives (h : PairAt σ l i j) (hi : Inst37 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i = false :=
  h.survives11 (inst11_of_inst37 hi) hp ho

theorem members (h : PairAt σ l i j) (hi : Inst37 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) (b : Bool) :
    let P := sect145 σ l p b
    let k := rep145 P i
    k ∈ reps145 P ∧ rep145 P j = k ∧ (mem145 P k).length = 2 ∧
      (∀ t ∈ cls145 P k, t = i ∨ t = j) ∧ mcoef145 P k = gam145 P i + gam145 P j :=
  h.members11 (inst11_of_inst37 hi) hp ho b

theorem cancels (h : PairAt σ l i j) (hi : Inst37 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) {x : Bits} (hx : (cut11 σ l p b).Dom x) :
    rep145 (sect145 σ l p b) i ∈ pairZ145 (sect145 σ l p b) ↔
      signBit σ x i ≠ signBit σ x j :=
  h.cancels11 (inst11_of_inst37 hi) hp ho hx

theorem of_col (hi : Inst37 σ) (ho : l (σ.dir p) = true)
    (hm : i ∈ σ.Re) (hn : j ∈ σ.Re) (he : i ≠ j)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i j = true) :
    PairAt σ l i j :=
  of_col11 (inst11_of_inst37 hi) ho hm hn he hc

theorem of_cancel (hi : Inst37 σ) (ho : l (σ.dir p) = true)
    (hm : k ∈ pairZ145 (sect145 σ l p b)) (hn : i ∈ σ.Re)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i k = true) :
    ∃ j, PairAt σ l i j ∧ rep145 (sect145 σ l p b) i = k := by
  let P := sect145 σ l p b
  obtain ⟨hk, he⟩ := List.mem_filter.mp hm
  obtain ⟨hr, hz⟩ := (rep_eq_iff145 P hk (hi.normal.realSub i hn)).mpr (colEq_symm145 hc)
  have hl : (mem145 P k).length = 2 := (of_decide_eq_true he).1
  have hi' : i ∈ mem145 P k := hr ▸ mem_mem145 P hn hz
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp
    (by rw [List.length_erase_of_mem hi', hl] : ((mem145 P k).erase i).length = 1)
  have hne : j ∈ (mem145 P k).erase i := by rw [hj]; simp
  obtain ⟨hne, hj'⟩ := (List.Nodup.mem_erase_iff (show (mem145 P k).Nodup from
    hi.normal.Renodup.filter _)).mp hne
  obtain ⟨hjk, hjm, _⟩ := mem_cls_of_mem145 P hi.normal.realSub hj'
  exact ⟨j, of_col hi ho hn hjm hne.symm (colEq_trans145 hc ((mem_cls145 _ _ _).mp hjk).2), hr⟩

#print axioms cancels
#print axioms of_cancel


end PairAt
end KnuthChart
