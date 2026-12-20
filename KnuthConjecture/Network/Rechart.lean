import KnuthConjecture.Network.Transfer

set_option autoImplicit false

namespace KnuthChart

open ValidateWeightedGENormalization (referencesInput)

/-- Number occurrences in the given order and set all unused inputs to zero. -/
private def relabel (sign : Nat → Bool) : List Nat → Subst145
  | [] => fun _ => (none, false)
  | i :: R => fun
    | 0 => (some i, sign i)
    | j + 1 => relabel sign R j

private theorem relabel_mem (sign : Nat → Bool) (R : List Nat) (i j : Nat) (b : Bool)
    (h : relabel sign R j = (some i, b)) : i ∈ R := by
  induction R generalizing j with
  | nil => simp [relabel] at h
  | cons k R ih =>
    cases j with
    | zero =>
      simp [relabel] at h
      exact List.mem_cons.mpr (.inl h.1.symm)
    | succ j => exact List.mem_cons.mpr (.inr (ih j h))

#print axioms relabel_mem

/-- Every complemented input shifts the weighted residue up by one. -/
private theorem relabel_count (sign : Nat → Bool) (R : List Nat) (x : Nat → Bool) :
    popcountBelow (R.length + 3) (val145 (relabel sign R) x) % 3 =
      (wsumOver sign R x + R.countP sign) % 3 := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    rw [List.length_cons, Nat.succ_add, popcountBelow, List.range_succ_eq_map,
      List.countP_cons, List.countP_map, List.countP_cons]
    change (popcountBelow (R.length + 3) (val145 (relabel sign R) x) +
      (if xor (x i) (sign i) then 1 else 0)) % 3 =
      (wcontrib sign i x + wsumOver sign R x + (R.countP sign + (if sign i then 1 else 0))) % 3
    by_cases h : sign i = true
    · cases hx : x i <;> simp [wcontrib, h, hx] <;> omega
    · simp [wcontrib, h]
      omega

#print axioms relabel_count

theorem witness (sign : Nat → Bool) (r : Nat) (R : List Nat) :
    ∃ c : Circuit, WF c ∧ (∀ i, referencesInput c i = true → i ∈ R) ∧ CorrectOn sign r R c := by
  obtain ⟨C, hw, _, hc⟩ :=
    KnuthUpper.upper_witness (R.length + 3) (r + R.countP sign) (by omega)
  obtain ⟨c, hwc, _, he⟩ :=
    KnuthTiny.absorb (n := R.length + 3) (r := r + R.countP sign) (by omega)
      C false hw (by simpa using hc)
  refine ⟨subCircuit145 (relabel sign R) c, WFFrom_sub145 _ c 0 hwc, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, b, _, hj⟩ := referencesInput_sub145 _ _ _ hi
    exact relabel_mem sign R i j b hj
  · intro x
    rw [circuitOutput_sub145, he, MOD, relabel_count, GMOD3]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

#print axioms witness

end KnuthChart

namespace KnuthChart

open ValidateWeightedGENormalization (referencesInput)

theorem forget {σ : State145} (h : Inst11 σ) {i : Nat} (hi : i ∈ σ.S) (hr : i ∉ σ.Re)
    {c : Circuit} (hw : WF c) (hc : ∀ j, referencesInput c j = true → j ∈ σ.Re)
    (he : CorrectOn σ.sign σ.r σ.Re c) :
    (∃ z : Nat → Bool, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z ∧
      z i = true ∧ (∀ j ∈ σ.S, j ≠ i → z j = false)) ∨
    (∃ τ : State145, Inst11 τ ∧ τ.S = σ.S.erase i ∧ τ.Re = σ.Re ∧
      τ.Fp.length = σ.Fp.length ∧ τ.x0 = σ.x0 ∧ τ.sign = σ.sign ∧ τ.r = σ.r ∧
      ∀ x0 y, CosetPts x0 (chartDirs τ.Fp τ.dir) y ↔
        CosetPts x0 (chartDirs σ.Fp σ.dir) y) := by
  obtain ⟨F, dir, hchart, hs, hl, hm, hmax, _⟩ :=
    exists_max145 [] (σ.S.erase i) (by simp) _ σ.Fp σ.dir rfl h.pre.chart
      (fun _ _ _ _ hk => by cases hk)
  by_cases hip : i ∈ F
  · left
    have hni : i ∉ σ.S.erase i :=
      (List.nodup_cons.mp ((List.perm_cons_erase hi).nodup_iff.mp h.pre.Snodup)).1
    refine ⟨dir i, (hs _ _).mp ?_, (hchart.coordinate i hip i hip).trans (unitDir_self i),
      fun j hj hji => hmax i hip hni j ((List.mem_erase_of_ne hji).mpr hj)⟩
    have e : pt145 F dir (fun _ => false) (fun p => decide (p = i)) = dir i := by
      funext j
      rw [pt145, Bool.false_xor, lin145_unit F dir hchart.nodup i j hip]
    rw [← e]
    exact pt145_mem _ _ _ _
  right
  have hFS : ∀ p ∈ F, p ∈ σ.S.erase i := by
    intro p hp
    rcases hm p hp with hF | hK
    · exact (List.mem_erase_of_ne (fun e : p = i => hip (e ▸ hp))).mpr (h.pre.pivotsSub p hF)
    · exact hK
  have hRS : ∀ j ∈ σ.Re, j ∈ σ.S.erase i := fun j hj =>
    (List.mem_erase_of_ne (fun e : j = i => hr (e ▸ hj))).mpr (h.pre.realSub j hj)
  let τ : State145 := { σ with c := c, S := σ.S.erase i, Fp := F, dir := dir }
  have hp : τ.Pre :=
    ⟨hw, h.pre.Snodup.erase i, h.pre.Renodup, hRS, fun j hj => hRS j (hc j hj), hchart, hFS,
      CorrectOnCoset_of_CorrectOn _ _ _ _ _ _ he⟩
  refine ⟨τ, ⟨hp, ?_, ?_⟩, rfl, rfl, hl, rfl, rfl, rfl, hs⟩
  · intro j hj
    refine (zeroCol_false145 F dir j).mp ?_
    rw [zeroCol_same145 σ.Fp F σ.dir dir h.pre.chart hchart hs]
    exact (zeroCol_false145 _ _ _).mpr (h.nonzero j (List.mem_of_mem_erase hj))
  · intro j hj k hk hjk
    refine Classical.byContradiction (fun hne => ?_)
    have heq : colEq145 F dir j k = true :=
      (colEq_true145 _ _ _ _).mpr (fun p hq => Classical.byContradiction (fun hn => hne ⟨p, hq, hn⟩))
    rw [colEq_same145 σ.Fp F σ.dir dir h.pre.chart hchart hs] at heq
    obtain ⟨p, hq, hn⟩ := h.distinct j (List.mem_of_mem_erase hj) k (List.mem_of_mem_erase hk) hjk
    exact hn ((colEq_true145 _ _ _ _).mp heq p hq)

#print axioms forget

end KnuthChart

namespace KnuthSpectrum

/-- The zero set up to translation determines the support size modulo three. -/
theorem support_congr (n : Nat) (c d : List Bool → Int) (z : List Bool) (hz : z ∈ allMasks n)
    (h : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔
      spec145 n d (xorM145 y z) % 3 = 0) : supp145 n c % 3 = supp145 n d % 3 := by
  have eq : ((allMasks n).map (fun y => spec145 n c y * spec145 n c y)).sum % 3 =
      ((allMasks n).map (fun y => spec145 n d y * spec145 n d y)).sum % 3 := by
    rw [← sum_map_perm_int145 (fun y => spec145 n d y * spec145 n d y)
      (shift_perm145 n z (mem_allMasks_iff145.mp hz)), List.map_map]
    apply sum_emod145
    intro y hy
    by_cases hc : spec145 n c y % 3 = 0
    · exact (sq_emod3_zero145 _ hc).trans (sq_emod3_zero145 _ ((h y hy).mp hc)).symm
    exact (sq_emod3_145 _ hc).trans (sq_emod3_145 _ (mt (h y hy).mpr hc)).symm
  have parse (f : List Bool → Int) :
      ((allMasks n).map (fun y => spec145 n f y * spec145 n f y)).sum % 3 =
        ((2 : Int) ^ n % 3 * ((supp145 n f : Int) % 3)) % 3 := by
    rw [parseval145, Int.mul_emod, supp_sq_mod145]
  rw [parse c, parse d] at eq
  rcases two_pow_mod3 n with he | he <;> rw [he] at eq <;> omega

#print axioms support_congr

theorem constant_congr (n : Nat) (c d : List Bool → Int)
    (h : ∀ y ∈ allMasks n, spec145 n c y % 3 = spec145 n d y % 3) :
    c (zerosM145 n) % 3 = d (zerosM145 n) % 3 := by
  have zero : ∀ y ∈ allMasks n, spec145 n (fun u => c u - d u) y % 3 = 0 := by
    intro y hy
    rw [spec_sub37]
    have := h y hy
    omega
  have := spec_zero145 n _ zero (zerosM145 n) (mem_allMasks_iff145.mpr (length_zerosM145 n))
  omega

#print axioms constant_congr

end KnuthSpectrum
