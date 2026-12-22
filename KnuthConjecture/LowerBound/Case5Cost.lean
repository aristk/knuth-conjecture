import KnuthConjecture.LowerBound.Cost

set_option autoImplicit false

/-- The parity of two coordinates. -/
def xor11 (i j : Nat) : Signal11 := fun x => xor (x i) (x j)

/-- The section by `x_i ⊕ x_j = e` along the pivot `p`. -/
abbrev sc11 (σ : State145) (i j p : Nat) (e : Bool) : State145 :=
  sect145 σ (xor11 i j) p e

/-- After the section, the coordinates `i` and `j` have the same form. -/
theorem xor11_colEq {σ : State145} {i j p : Nat} (hpl : σ.dir p i ≠ σ.dir p j) (e : Bool) :
    colEq145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir i j = true := by
  rw [colEq_true145]
  intro q _
  show pivotDirection (xor11 i j) σ.dir p q i = pivotDirection (xor11 i j) σ.dir p q j
  unfold pivotDirection
  by_cases hq : xor11 i j (σ.dir q) = true
  · rw [ite_eq_left hq]
    show xor (σ.dir q i) (σ.dir p i) = xor (σ.dir q j) (σ.dir p j)
    have h1 : xor (σ.dir q i) (σ.dir q j) = true := hq
    revert h1 hpl
    cases σ.dir q i <;> cases σ.dir q j <;> cases σ.dir p i <;> cases σ.dir p j <;> simp
  · rw [ite_eq_right hq]
    have h1 : xor (σ.dir q i) (σ.dir q j) = false := by
      cases h : xor (σ.dir q i) (σ.dir q j)
      · rfl
      · exact absurd h hq
    revert h1
    cases σ.dir q i <;> cases σ.dir q j <;> simp

/-- The class of `x_i` after the section: it holds exactly the two real forms `i` and `j`, when no
    real form vanishes. -/
theorem pair_data11 {σ : State145} (hi : Inst11 σ) {i j p : Nat} (hiR : i ∈ σ.Re) (hjR : j ∈ σ.Re)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j) (e : Bool)
    (hOne : hOne145 (sc11 σ i j p e) = 0) :
    rep145 (sc11 σ i j p e) i ∈ reps145 (sc11 σ i j p e) ∧
      rep145 (sc11 σ i j p e) j = rep145 (sc11 σ i j p e) i ∧
      (mem145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i)).length = 2 := by
  have hP := sect145_pre hi.pre (xor11 i j) hp e
  have hiS : i ∈ σ.S := hi.pre.realSub i hiR
  have hjS : j ∈ σ.S := hi.pre.realSub j hjR
  have hcol := xor11_colEq hpl e
  have hzi : zeroCol145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir i = false := by
    cases hz : zeroCol145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir i
    · rfl
    · exfalso
      have : 0 < hOne145 (sc11 σ i j p e) :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hiR, hz⟩)
      omega
  have hzj : zeroCol145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir j = false := by
    rw [← zeroCol_congr145 _ _ hcol]
    exact hzi
  have hrk : rep145 (sc11 σ i j p e) i ∈ reps145 (sc11 σ i j p e) :=
    rep_mem_reps145 _ ((mem_nz145 _ i).mpr ⟨hiS, hzi⟩)
  have hrj : rep145 (sc11 σ i j p e) j = rep145 (sc11 σ i j p e) i :=
    (rep_congr145 (sc11 σ i j p e) hjS (colEq_symm145 hcol)).symm.symm
  refine ⟨hrk, hrj, ?_⟩
  have hcls := (section_class_distinct145 hi.pre hi.distinct hp e hrk)
  have hle : (mem145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i)).length ≤ 2 :=
    Nat.le_trans hcls.2.2.1 hcls.2.1
  have hmi := mem_mem145 (sc11 σ i j p e) hiR hzi
  have hmj : j ∈ mem145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i) := by
    rw [← hrj]
    exact mem_mem145 (sc11 σ i j p e) hjR hzj
  have hge := nodup_length_le145 [i, j] _ (by simp [hij]) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hmi
    · exact hmj)
  simp only [List.length_cons, List.length_nil] at hge
  omega

/-- A real pair `{k₁, k₂}` disjoint from `{i, j}` that merges in the cut `x_i ⊕ x_j = e` into an
    auxiliary form: its representative `k` has a constant sum. -/
def SecondPair11 (σ : State145) (i j p : Nat) (e : Bool) : Prop :=
  ∃ k k1 k2 : Nat, k1 ∈ σ.Re ∧ k2 ∈ σ.Re ∧ k1 ≠ k2 ∧ k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧
    rep145 (sc11 σ i j p e) k1 = k ∧ rep145 (sc11 σ i j p e) k2 = k ∧
    k ∈ (cut11 σ (xor11 i j) p e).S ∧ k ∉ (cut11 σ (xor11 i j) p e).Re ∧
    k ∈ (cut11 σ (xor11 i j) p (!e)).Re

/-- On a half where `{i, j}` survives and the pairs balance, another pair merges into a constant
    sum. -/
theorem second_pair11 {σ : State145} (hi : Inst11 σ) {i j p : Nat} (hiR : i ∈ σ.Re)
    (hjR : j ∈ σ.Re) (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j) (e : Bool)
    (hOne : hOne145 (sc11 σ i j p e) = 0)
    (hZB : (pairZ145 (sc11 σ i j p e)).length = (pairB145 (sc11 σ i j p e)).length)
    (hm : mcoef145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i) % 3 ≠ 0) :
    SecondPair11 σ i j p e := by
  unfold SecondPair11
  have hP := sect145_pre hi.pre (xor11 i j) hp e
  obtain ⟨hrk, hrj, hlen⟩ := pair_data11 hi hiR hjR hij hp hpl e hOne
  have hkB : rep145 (sc11 σ i j p e) i ∈ pairB145 (sc11 σ i j p e) := by
    unfold pairB145
    exact List.mem_filter.mpr ⟨hrk, by simp [hlen, hm]⟩
  have hpos : 0 < (pairZ145 (sc11 σ i j p e)).length := by
    rw [hZB]
    exact List.length_pos_of_mem hkB
  obtain ⟨k', hk'⟩ := List.exists_mem_of_length_pos hpos
  unfold pairZ145 at hk'
  obtain ⟨hk'r, hk'p⟩ := List.mem_filter.mp hk'
  have hk'p' := of_decide_eq_true hk'p
  have hkB' : (mem145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i)).length = 2 ∧
      mcoef145 (sc11 σ i j p e) (rep145 (sc11 σ i j p e) i) % 3 ≠ 0 := ⟨hlen, hm⟩
  have hne : k' ≠ rep145 (sc11 σ i j p e) i := fun e' => hm (by rw [← e']; exact hk'p'.2)
  obtain ⟨k1, k2, hk12⟩ : ∃ a b, mem145 (sc11 σ i j p e) k' = [a, b] := by
    have h := hk'p'.1
    cases hl : mem145 (sc11 σ i j p e) k' with
    | nil => rw [hl] at h; simp at h
    | cons a t =>
      cases t with
      | nil => rw [hl] at h; simp at h
      | cons b t' =>
        cases t' with
        | nil => exact ⟨a, b, rfl⟩
        | cons c t'' => rw [hl] at h; simp at h
  have hnd : (mem145 (sc11 σ i j p e) k').Nodup := hi.pre.Renodup.filter _
  rw [hk12] at hnd
  have h1 := mem_cls_of_mem145 (sc11 σ i j p e) hP.realSub
    (show k1 ∈ mem145 (sc11 σ i j p e) k' by rw [hk12]; simp)
  have h2 := mem_cls_of_mem145 (sc11 σ i j p e) hP.realSub
    (show k2 ∈ mem145 (sc11 σ i j p e) k' by rw [hk12]; simp)
  have hri : rep145 (sc11 σ i j p e) i = rep145 (sc11 σ i j p e) i := rfl
  refine ⟨k', k1, k2, h1.2.1, h2.2.1, fun e' => (List.nodup_cons.mp hnd).1 (by simp [e']),
    fun e' => hne (by rw [← h1.2.2.2, e']), fun e' => hne (by rw [← h1.2.2.2, ← hrj, e']),
    fun e' => hne (by rw [← h2.2.2.2, e']), fun e' => hne (by rw [← h2.2.2.2, ← hrj, e']),
    h1.2.2.2, h2.2.2.2, hk'r, ?_, ?_⟩
  · intro hin
    have := (List.mem_filter.mp hin).2
    simp only [decide_eq_true_eq] at this
    exact this hk'p'.2
  · have hsw := phase_swap_distinct145 hi.pre hi.distinct hp e hk'r hk'p'.1
    have hne' : mcoef145 (sect145 σ (xor11 i j) p (!e)) k' % 3 ≠ 0 := fun h0 =>
      (hsw.mp h0) hk'p'.2
    exact List.mem_filter.mpr ⟨hk'r, decide_eq_true hne'⟩

/-- **The price side of Case 5.**  If both halves of `x_i ⊕ x_j = e` cost more than the four units
    that the circuit supplies, then both cost exactly six, and on a half where the merged pair
    `{i, j}` has a nonconstant sum, another real pair merges into a constant sum. -/
theorem case5_cost11 {σ : State145} (hi : Inst11 σ) {i j p : Nat} (hiR : i ∈ σ.Re)
    (hjR : j ∈ σ.Re) (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hcost : ∀ e, 4 < cost11 σ (xor11 i j) p e) :
    ∃ e : Bool, cost11 σ (xor11 i j) p e = 6 ∧ cost11 σ (xor11 i j) p (!e) = 6 ∧
      rep145 (sc11 σ i j p e) j = rep145 (sc11 σ i j p e) i ∧
      rep145 (sc11 σ i j p e) i ∈ (cut11 σ (xor11 i j) p e).Re ∧ SecondPair11 σ i j p e := by
  have h6 : ∀ e, 6 ≤ cost11 σ (xor11 i j) p e := fun e => by
    have h1 := cost_even11 σ (xor11 i j) p e
    have h2 := hcost e
    omega
  have hpair := cost_pair11 hi (xor11 i j) hp false
  have hexF := cost_exact11 hi (xor11 i j) hp false
  have hexT := cost_exact11 hi (xor11 i j) hp (!false)
  dsimp only at hpair hexF hexT
  have e1 : hOne145 (sect145 σ (xor11 i j) p (!false)) = hOne145 (sect145 σ (xor11 i j) p false) :=
    rfl
  have e2 : hZero145 (sect145 σ (xor11 i j) p (!false))
      = hZero145 (sect145 σ (xor11 i j) p false) := rfl
  have e3 : pairC145 (sect145 σ (xor11 i j) p (!false))
      = pairC145 (sect145 σ (xor11 i j) p false) := rfl
  have e4 : pairD145 (sect145 σ (xor11 i j) p (!false))
      = pairD145 (sect145 σ (xor11 i j) p false) := rfl
  rw [e1, e2, e3, e4] at hexT
  have hF := h6 false
  have hT := h6 (!false)
  have c6F : cost11 σ (xor11 i j) p false = 6 := by omega
  have c6T : cost11 σ (xor11 i j) p (!false) = 6 := by omega
  have hO : hOne145 (sect145 σ (xor11 i j) p false) = 0 := by omega
  have hOT : hOne145 (sect145 σ (xor11 i j) p (!false)) = 0 := by rw [e1]; exact hO
  have hZBF : (pairZ145 (sect145 σ (xor11 i j) p false)).length
      = (pairB145 (sect145 σ (xor11 i j) p false)).length := by
    omega
  have hZBT : (pairZ145 (sect145 σ (xor11 i j) p (!false))).length
      = (pairB145 (sect145 σ (xor11 i j) p (!false))).length := by
    omega
  obtain ⟨hrk, hrj, hlen⟩ := pair_data11 hi hiR hjR hij hp hpl false hO
  by_cases hm : mcoef145 (sc11 σ i j p false) (rep145 (sc11 σ i j p false) i) % 3 = 0
  · -- the other half
    obtain ⟨hrkT, hrjT, hlenT⟩ := pair_data11 hi hiR hjR hij hp hpl (!false) hOT
    have hsw := phase_swap_distinct145 hi.pre hi.distinct hp (!false) hrkT hlenT
    have hmT : mcoef145 (sc11 σ i j p (!false)) (rep145 (sc11 σ i j p (!false)) i) % 3 ≠ 0 :=
      hsw.mp hm
    refine ⟨!false, c6T, c6F, hrjT, ?_, second_pair11 hi hiR hjR hij hp hpl (!false) hOT hZBT hmT⟩
    exact List.mem_filter.mpr ⟨hrkT, decide_eq_true hmT⟩
  · refine ⟨false, c6F, c6T, hrj, ?_, second_pair11 hi hiR hjR hij hp hpl false hO hZBF hm⟩
    exact List.mem_filter.mpr ⟨hrk, decide_eq_true hm⟩
