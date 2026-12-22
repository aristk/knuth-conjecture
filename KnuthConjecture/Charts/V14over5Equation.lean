import KnuthConjecture.Charts.V14over5Layers

open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp)

/-- `f` is an affine function of the inputs. -/
def Affine145 (f : (Nat → Bool) → Bool) : Prop :=
  ∃ (L : List Nat) (b : Bool), ∀ x, f x = xor (parityOver L x) b

theorem bxor_cancel145 {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  have h' : xor (xor a c) c = xor (xor b c) c := by rw [h]
  rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false] at h'

/-- Moving both bits by `d`, one of them against, flips their sum. -/
theorem bxor_flip145 (a b d : Bool) : xor (xor a d) (xor b (!d)) = !(xor a b) := by
  rw [Bool.xor_not, Bool.xor_not, Bool.xor_comm b d, Bool.xor_assoc, ← Bool.xor_assoc d d b,
    Bool.xor_self, Bool.false_xor]

/-- Class sizes and the phase swap use distinctness, even when auxiliary forms
    contribute to the rank. -/
def DistinctCols145 (σ : State145) : Prop :=
  ∀ i ∈ σ.S, ∀ j ∈ σ.S, i ≠ j → ∃ p ∈ σ.Fp, σ.dir p i ≠ σ.dir p j

/-- Two coordinates of a class of one equation differ on the eliminated pivot. -/
theorem section_pair_distinct145 {σ : State145} (hd : DistinctCols145 σ)
    {ell : (Nat → Bool) → Bool} {p : Nat}
    {i j : Nat} (hi : i ∈ σ.S) (hj : j ∈ σ.S) (hij : i ≠ j)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection ell σ.dir p) i j = true) :
    σ.dir p i ≠ σ.dir p j := by
  intro heq
  obtain ⟨q, hqF, hq⟩ := hd i hi j hj hij
  by_cases e : q = p
  · rw [e] at hq
    exact hq heq
  · have h1 := (colEq_true145 _ _ _ _).mp hc q ((List.mem_erase_of_ne e).mpr hqF)
    unfold pivotDirection at h1
    cases hl : ell (σ.dir q)
    · rw [hl] at h1
      simp at h1
      exact hq h1
    · rw [hl] at h1
      simp only [ite_true, xorDir] at h1
      rw [heq] at h1
      exact hq (bxor_cancel145 h1)

theorem section_cls_le_distinct145 {σ : State145} (h : σ.Pre) (hd : DistinctCols145 σ)
    (ell : (Nat → Bool) → Bool) (p : Nat)
    (e : Bool) (k : Nat) : (cls145 (sect145 σ ell p e) k).length ≤ 2 := by
  have hnd : (cls145 (sect145 σ ell p e) k).Nodup := h.Snodup.filter _
  have hmem : ∀ x ∈ cls145 (sect145 σ ell p e) k, x ∈ σ.S ∧
      colEq145 (σ.Fp.erase p) (pivotDirection ell σ.dir p) k x = true :=
    fun x hx => (mem_cls145 _ k x).mp hx
  rcases hl : cls145 (sect145 σ ell p e) k with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp
  · simp
  · simp
  · exfalso
    rw [hl] at hnd hmem
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self)
    have hac : a ≠ c := fun e =>
      (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hbc : b ≠ c := fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (e ▸ List.mem_cons_self)
    have h1 := section_pair_distinct145 hd ha.1 hb.1 hab (colEq_trans145 (colEq_symm145 ha.2) hb.2)
    have h2 := section_pair_distinct145 hd ha.1 hc.1 hac (colEq_trans145 (colEq_symm145 ha.2) hc.2)
    have h3 := section_pair_distinct145 hd hb.1 hc.1 hbc (colEq_trans145 (colEq_symm145 hb.2) hc.2)
    exact h3 ((Bool.eq_not_of_ne (Ne.symm h1)).trans (Bool.eq_not_of_ne (Ne.symm h2)).symm)

theorem mem_cls_of_mem145 (P : State145) (hRe : ∀ i ∈ P.Re, i ∈ P.S) {k j : Nat}
    (hj : j ∈ mem145 P k) :
    j ∈ cls145 P k ∧ j ∈ P.Re ∧ zeroCol145 P.Fp P.dir j = false ∧ rep145 P j = k := by
  unfold mem145 at hj
  obtain ⟨hjR, hc⟩ := List.mem_filter.mp hj
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  have hjS := hRe j hjR
  refine ⟨(mem_cls145 P k j).mpr ⟨hjS, ?_⟩, hjR, hc.1, hc.2⟩
  rw [← hc.2]
  exact colEq_symm145 (rep_colEq145 P hjS).2

theorem mem_mem145 (P : State145) {i : Nat} (hi : i ∈ P.Re)
    (hz : zeroCol145 P.Fp P.dir i = false) : i ∈ mem145 P (rep145 P i) :=
  List.mem_filter.mpr ⟨hi, by simp [hz]⟩

/-- The sizes of a class of one equation, and when its coefficient is nonzero. -/
theorem section_class_distinct145 {σ : State145} (h : σ.Pre) (hd : DistinctCols145 σ)
    {ell : (Nat → Bool) → Bool} {p : Nat}
    (hp : p ∈ σ.Fp) (e : Bool) {k : Nat} (hk : k ∈ reps145 (sect145 σ ell p e)) :
    1 ≤ (cls145 (sect145 σ ell p e) k).length ∧
    (cls145 (sect145 σ ell p e) k).length ≤ 2 ∧
    (mem145 (sect145 σ ell p e) k).length ≤ (cls145 (sect145 σ ell p e) k).length ∧
    ((mem145 (sect145 σ ell p e) k).length = 0 → mcoef145 (sect145 σ ell p e) k % 3 = 0) ∧
    ((mem145 (sect145 σ ell p e) k).length = 1 → mcoef145 (sect145 σ ell p e) k % 3 ≠ 0) := by
  have hP := sect145_pre h ell hp e
  have hkS : k ∈ (sect145 σ ell p e).S := ((mem_nz145 _ k).mp ((mem_reps145 _ k).mp hk).1).1
  refine ⟨List.length_pos_of_mem (cls_self145 _ hkS), section_cls_le_distinct145 h hd ell p e k,
    nodup_length_le145 _ _ (h.Renodup.filter _)
      (fun a ha => (mem_cls_of_mem145 _ hP.realSub ha).1), fun hm => ?_, fun hm => ?_⟩
  · unfold mcoef145
    rw [List.length_eq_zero_iff.mp hm]
    rfl
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hm
    unfold mcoef145
    rw [ha]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact gam_ne145 _ a

theorem mem_of_length145 (L M : List Nat) (hL : L.Nodup) (hsub : ∀ a ∈ L, a ∈ M)
    (hlen : M.length ≤ L.length) : ∀ a ∈ M, a ∈ L := by
  intro a ha
  refine Classical.byContradiction (fun haL => ?_)
  have h1 := nodup_length_le145 L (M.erase a) hL (fun b hb =>
    (List.mem_erase_of_ne (fun e : b = a => haL (e ▸ hb))).mpr (hsub b hb))
  rw [List.length_erase_of_mem ha] at h1
  have := List.length_pos_of_mem ha
  omega

theorem pivotBase_flip145 (ell : (Nat → Bool) → Bool) (dir : Nat → Nat → Bool) (p : Nat)
    (b : Bool) (x0 : Nat → Bool) :
    pivotBase ell dir p (!b) x0 = xorDir (pivotBase ell dir p b x0) (dir p) := by
  unfold pivotBase
  by_cases h : ell x0 = b
  · have h' : ell x0 ≠ !b := by
      rw [h]
      cases b <;> decide
    rw [ite_eq_left h, ite_eq_right h']
  · have h' : ell x0 = !b := Bool.eq_not_of_ne h
    rw [ite_eq_right h, ite_eq_left h']
    funext i
    show x0 i = xor (xor (x0 i) (dir p i)) (dir p i)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem mod3_swap145 (x y : Nat) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    ((x + y) % 3 = 0 ↔ (x + 2 * y) % 3 ≠ 0) ∧ ((x + 2 * y) % 3 = 0 ↔ (x + y) % 3 ≠ 0) := by
  rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h1 <;>
    rcases (show y % 3 = 1 ∨ y % 3 = 2 by omega) with h2 | h2 <;>
    omega

/-- A pair of real forms is preserved in one phase and cancelled in the other. -/
theorem phase_swap_distinct145 {σ : State145} (h : σ.Pre) (hd : DistinctCols145 σ)
    {ell : (Nat → Bool) → Bool} {p : Nat}
    (hp : p ∈ σ.Fp) (e : Bool) {k : Nat} (hk : k ∈ reps145 (sect145 σ ell p e))
    (h2 : (mem145 (sect145 σ ell p e) k).length = 2) :
    mcoef145 (sect145 σ ell p (!e)) k % 3 = 0 ↔ mcoef145 (sect145 σ ell p e) k % 3 ≠ 0 := by
  have hP := sect145_pre h ell hp e
  have hnd : (mem145 (sect145 σ ell p e) k).Nodup := h.Renodup.filter _
  have hkS : k ∈ σ.S :=
    ((mem_nz145 (sect145 σ ell p e) k).mp ((mem_reps145 _ k).mp hk).1).1
  have hkm : k ∈ mem145 (sect145 σ ell p e) k :=
    mem_of_length145 _ _ hnd (fun a ha => (mem_cls_of_mem145 _ hP.realSub ha).1)
      (by rw [h2]; exact section_cls_le_distinct145 h hd ell p e k) k (cls_self145 _ hkS)
  obtain ⟨j, hj⟩ : ∃ j, (mem145 (sect145 σ ell p e) k).erase k = [j] :=
    List.length_eq_one_iff.mp (by rw [List.length_erase_of_mem hkm, h2])
  have hjm' : j ∈ (mem145 (sect145 σ ell p e) k).erase k := by
    rw [hj]
    exact List.mem_cons_self
  have hjk : j ≠ k := ((List.Nodup.mem_erase_iff hnd).mp hjm').1
  have hjm : j ∈ mem145 (sect145 σ ell p e) k := List.mem_of_mem_erase hjm'
  obtain ⟨hjc, _, _, hjr⟩ := mem_cls_of_mem145 _ hP.realSub hjm
  obtain ⟨hjS, hcol⟩ := (mem_cls145 _ k j).mp hjc
  have hdir : σ.dir p k ≠ σ.dir p j := section_pair_distinct145 hd hkS hjS (Ne.symm hjk) hcol
  have hsum : ∀ b, mcoef145 (sect145 σ ell p b) k
      = gam145 (sect145 σ ell p b) k + gam145 (sect145 σ ell p b) j := by
    intro b
    show ((mem145 (sect145 σ ell p e) k).map (gam145 (sect145 σ ell p b))).sum = _
    rw [sum_map_erase145 _ _ k hkm, hj]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hgk : ∀ b, gam145 (sect145 σ ell p b) k = coeff145 σ.sign k := by
    intro b
    have hr : rep145 (sect145 σ ell p b) k = k := ((mem_reps145 _ k).mp hk).2
    unfold gam145 kappa145
    rw [hr, Bool.xor_self]
    rfl
  have hgj : ∀ b, gam145 (sect145 σ ell p b) j
      = if xor ((sect145 σ ell p b).x0 j) ((sect145 σ ell p b).x0 k)
        then 2 * coeff145 σ.sign j else coeff145 σ.sign j := by
    intro b
    have hr : rep145 (sect145 σ ell p b) j = k := hjr
    unfold gam145 kappa145
    rw [hr]
    rfl
  have hflip : xor ((sect145 σ ell p (!e)).x0 j) ((sect145 σ ell p (!e)).x0 k)
      = !(xor ((sect145 σ ell p e).x0 j) ((sect145 σ ell p e).x0 k)) := by
    show xor (pivotBase ell σ.dir p (!e) σ.x0 j) (pivotBase ell σ.dir p (!e) σ.x0 k)
      = !(xor (pivotBase ell σ.dir p e σ.x0 j) (pivotBase ell σ.dir p e σ.x0 k))
    rw [pivotBase_flip145]
    show xor (xor (pivotBase ell σ.dir p e σ.x0 j) (σ.dir p j))
        (xor (pivotBase ell σ.dir p e σ.x0 k) (σ.dir p k))
      = !(xor (pivotBase ell σ.dir p e σ.x0 j) (pivotBase ell σ.dir p e σ.x0 k))
    rw [Bool.eq_not_of_ne hdir, bxor_flip145]
  rw [hsum (!e), hsum e, hgk, hgk, hgj, hgj, hflip]
  have h12 := mod3_swap145 _ _ (coeff_ne145 σ.sign k) (coeff_ne145 σ.sign j)
  cases xor ((sect145 σ ell p e).x0 j) ((sect145 σ ell p e).x0 k)
  · exact h12.2
  · exact h12.1

/-- Pairs of two real forms whose coefficient survives. -/
def pairB145 (P : State145) : List Nat :=
  (reps145 P).filter (fun k => decide ((mem145 P k).length = 2 ∧ mcoef145 P k % 3 ≠ 0))

/-- Pairs of two real forms that cancel. -/
def pairZ145 (P : State145) : List Nat :=
  (reps145 P).filter (fun k => decide ((mem145 P k).length = 2 ∧ mcoef145 P k % 3 = 0))

/-- Pairs with one real form. -/
def pairC145 (P : State145) : List Nat :=
  (reps145 P).filter (fun k => decide ((cls145 P k).length = 2 ∧ (mem145 P k).length = 1))

/-- Pairs of two auxiliary forms. -/
def pairD145 (P : State145) : List Nat :=
  (reps145 P).filter (fun k => decide ((cls145 P k).length = 2 ∧ (mem145 P k).length = 0))

/-- The vanishing real forms. -/
def hOne145 (P : State145) : Nat := (P.Re.filter (zeroCol145 P.Fp P.dir)).length

/-- The vanishing auxiliary forms. -/
def hZero145 (P : State145) : Nat :=
  (P.S.filter (fun i => zeroCol145 P.Fp P.dir i && !decide (i ∈ P.Re))).length

theorem pairZ_swap_distinct145 {σ : State145} (h : σ.Pre) (hd : DistinctCols145 σ)
    (ell : (Nat → Bool) → Bool) {p : Nat}
    (hp : p ∈ σ.Fp) (e : Bool) :
    pairZ145 (sect145 σ ell p (!e)) = pairB145 (sect145 σ ell p e) := by
  show (reps145 (sect145 σ ell p e)).filter (fun k => decide
        ((mem145 (sect145 σ ell p e) k).length = 2 ∧ mcoef145 (sect145 σ ell p (!e)) k % 3 = 0))
      = (reps145 (sect145 σ ell p e)).filter (fun k => decide
        ((mem145 (sect145 σ ell p e) k).length = 2 ∧ mcoef145 (sect145 σ ell p e) k % 3 ≠ 0))
  exact List.filter_congr (fun k hk => decide_eq_decide.mpr
    ⟨fun h' => ⟨h'.1, (phase_swap_distinct145 h hd hp e hk h'.1).mp h'.2⟩,
      fun h' => ⟨h'.1, (phase_swap_distinct145 h hd hp e hk h'.1).mpr h'.2⟩⟩)

theorem cleanSub_fst145 (P : State145) (i : Nat) :
    (cleanSub145 P i).1 = if i ∈ P.S then
      (if zeroCol145 P.Fp P.dir i then none else some (rep145 P i)) else some i := by
  unfold cleanSub145
  by_cases hi : i ∈ P.S
  · rw [ite_eq_left hi, ite_eq_left hi]
    cases zeroCol145 P.Fp P.dir i <;> rfl
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem class_type145 (n m : Nat) (q : Prop) [Decidable q] (hn : 1 ≤ n) (hn2 : n ≤ 2)
    (hm : m ≤ n) (h0 : m = 0 → q) (h1 : m = 1 → ¬ q) :
    m = (if ¬ q then 1 else 0) + (if m = 2 ∧ ¬ q then 1 else 0)
        + 2 * (if m = 2 ∧ q then 1 else 0) ∧
    n + (if m = 2 ∧ q then 1 else 0) = m + (if q then 1 else 0)
        + (if n = 2 ∧ m = 1 then 1 else 0) + (if n = 2 ∧ m = 0 then 1 else 0) := by
  have hn' : n = 1 ∨ n = 2 := by omega
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h
  · have hq := h0 h
    rcases hn' with h' | h' <;> simp [h, h', hq]
  · have hq := h1 h
    rcases hn' with h' | h' <;> simp [h, h', hq]
  · rcases hn' with h' | h'
    · omega
    · by_cases hq : q <;> simp [h, h', hq]

theorem class_counts145 (P : State145) (L : List Nat)
    (hL : ∀ k ∈ L, 1 ≤ (cls145 P k).length ∧ (cls145 P k).length ≤ 2 ∧
      (mem145 P k).length ≤ (cls145 P k).length ∧
      ((mem145 P k).length = 0 → mcoef145 P k % 3 = 0) ∧
      ((mem145 P k).length = 1 → mcoef145 P k % 3 ≠ 0)) :
    (L.map (fun k => (mem145 P k).length)).sum
        = (L.filter (fun k => decide (mcoef145 P k % 3 ≠ 0))).length
          + (L.filter (fun k => decide ((mem145 P k).length = 2 ∧ mcoef145 P k % 3 ≠ 0))).length
          + 2 * (L.filter (fun k =>
              decide ((mem145 P k).length = 2 ∧ mcoef145 P k % 3 = 0))).length ∧
    (L.map (fun k => (cls145 P k).length)).sum
        + (L.filter (fun k => decide ((mem145 P k).length = 2 ∧ mcoef145 P k % 3 = 0))).length
      = (L.map (fun k => (mem145 P k).length)).sum
        + (L.filter (fun k => decide (mcoef145 P k % 3 = 0))).length
        + (L.filter (fun k => decide ((cls145 P k).length = 2 ∧ (mem145 P k).length = 1))).length
        + (L.filter (fun k =>
            decide ((cls145 P k).length = 2 ∧ (mem145 P k).length = 0))).length := by
  simp only [length_filter_sum145, decide_eq_true_eq]
  induction L with
  | nil => simp
  | cons k L ih =>
    have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    obtain ⟨a1, a2, a3, a4, a5⟩ := hL k List.mem_cons_self
    have hk := class_type145 _ _ (mcoef145 P k % 3 = 0) a1 a2 a3 a4 a5
    simp only [List.map_cons, List.sum_cons, ne_eq] at ht ⊢
    omega

theorem rep_eq_iff145 (P : State145) {k : Nat} (hk : k ∈ reps145 P) {j : Nat} (hj : j ∈ P.S) :
    (rep145 P j = k ∧ zeroCol145 P.Fp P.dir j = false) ↔ colEq145 P.Fp P.dir k j = true := by
  obtain ⟨hknz, hkr⟩ := (mem_reps145 P k).mp hk
  obtain ⟨_, hkz⟩ := (mem_nz145 P k).mp hknz
  constructor
  · rintro ⟨h1, _⟩
    rw [← h1]
    exact colEq_symm145 (rep_colEq145 P hj).2
  · intro h
    refine ⟨?_, ?_⟩
    · exact (rep_congr145 P hj (colEq_symm145 h)).trans hkr
    · rw [← zeroCol_congr145 _ _ h]
      exact hkz

theorem sum_classes145 (P : State145) (hS : (reps145 P).Nodup) (L : List Nat)
    (hL : ∀ j ∈ L, j ∈ nz145 P) :
    L.length = ((reps145 P).map (fun k =>
      (L.filter (fun j => decide (rep145 P j = k))).length)).sum := by
  have h := sum_by_key145 (rep145 P) (fun _ => 1) (reps145 P) hS L
    (fun j hj => rep_mem_reps145 P (hL j hj))
  rw [sum_ones145] at h
  rw [h]
  exact congrArg List.sum (List.map_congr_left (fun k _ => sum_ones145 _))

theorem state_counts145 (P : State145) (h : P.Pre) :
    P.Re.length = hOne145 P + ((reps145 P).map (fun k => (mem145 P k).length)).sum ∧
    P.S.length = hOne145 P + hZero145 P
      + ((reps145 P).map (fun k => (cls145 P k).length)).sum := by
  have hRn : (reps145 P).Nodup := reps_nodup145 h.Snodup
  have hR : (P.Re.filter (fun i => !zeroCol145 P.Fp P.dir i)).length
      = ((reps145 P).map (fun k => (mem145 P k).length)).sum := by
    rw [sum_classes145 P hRn _ (fun j hj => by
      obtain ⟨hj1, hj2⟩ := List.mem_filter.mp hj
      exact (mem_nz145 P j).mpr ⟨h.realSub j hj1, by simpa using hj2⟩)]
    refine congrArg List.sum (List.map_congr_left (fun k _ => congrArg List.length ?_))
    unfold mem145
    rw [List.filter_filter]
    exact List.filter_congr (fun j _ => Bool.and_comm _ _)
  have hS : (nz145 P).length = ((reps145 P).map (fun k => (cls145 P k).length)).sum := by
    rw [sum_classes145 P hRn _ (fun j hj => hj)]
    refine congrArg List.sum (List.map_congr_left (fun k hk => congrArg List.length ?_))
    unfold nz145 cls145
    rw [List.filter_filter]
    refine List.filter_congr (fun j hj => ?_)
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact rep_eq_iff145 P hk hj
  refine ⟨?_, ?_⟩
  · have := length_filter_not145 (zeroCol145 P.Fp P.dir) P.Re
    unfold hOne145
    omega
  · have h1 := length_filter_not145 (zeroCol145 P.Fp P.dir) P.S
    have h2 := length_filter_not145 (fun i => decide (i ∈ P.Re))
      (P.S.filter (zeroCol145 P.Fp P.dir))
    have h3 : ((P.S.filter (zeroCol145 P.Fp P.dir)).filter (fun i => decide (i ∈ P.Re))).length
        = hOne145 P :=
      nodup_length_eq145 _ _ ((h.Snodup.filter _).filter _) (h.Renodup.filter _) (fun a => by
        rw [List.mem_filter, List.mem_filter, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h' => ⟨h'.2, h'.1.2⟩, fun h' => ⟨⟨h.realSub a h'.1, h'.2⟩, h'.1⟩⟩)
    have h4 : ((P.S.filter (zeroCol145 P.Fp P.dir)).filter (fun i => !decide (i ∈ P.Re))).length
        = hZero145 P := by
      unfold hZero145
      rw [List.filter_filter]
      exact congrArg List.length (List.filter_congr (fun i _ => Bool.and_comm _ _))
    have h5 : (nz145 P).length = (P.S.filter (fun i => !zeroCol145 P.Fp P.dir i)).length := rfl
    omega

/-- The parent in terms of the classes of one equation. -/
theorem section_counts_distinct145 {σ : State145} (h : σ.Pre) (hd : DistinctCols145 σ)
    {ell : (Nat → Bool) → Bool} {p : Nat}
    (hp : p ∈ σ.Fp) (e : Bool) :
    σ.Re.length = hOne145 (sect145 σ ell p e) + (clean145 (sect145 σ ell p e)).Re.length
        + (pairB145 (sect145 σ ell p e)).length + 2 * (pairZ145 (sect145 σ ell p e)).length ∧
    σ.S.length + (pairZ145 (sect145 σ ell p e)).length
        + (clean145 (sect145 σ ell p e)).Re.length
      = hZero145 (sect145 σ ell p e) + σ.Re.length + (clean145 (sect145 σ ell p e)).S.length
        + (pairC145 (sect145 σ ell p e)).length + (pairD145 (sect145 σ ell p e)).length := by
  have hP := sect145_pre h ell hp e
  have h1 : σ.Re.length = hOne145 (sect145 σ ell p e)
        + ((reps145 (sect145 σ ell p e)).map
          (fun k => (mem145 (sect145 σ ell p e) k).length)).sum ∧
      σ.S.length = hOne145 (sect145 σ ell p e) + hZero145 (sect145 σ ell p e)
        + ((reps145 (sect145 σ ell p e)).map
          (fun k => (cls145 (sect145 σ ell p e) k).length)).sum := state_counts145 _ hP
  have h2 := class_counts145 (sect145 σ ell p e) (reps145 (sect145 σ ell p e))
    (fun k hk => section_class_distinct145 h hd hp e hk)
  have h3 := length_filter_not145 (fun k => decide (mcoef145 (sect145 σ ell p e) k % 3 ≠ 0))
    (reps145 (sect145 σ ell p e))
  have h4 : (reps145 (sect145 σ ell p e)).filter
        (fun k => !decide (mcoef145 (sect145 σ ell p e) k % 3 ≠ 0))
      = (reps145 (sect145 σ ell p e)).filter
        (fun k => decide (mcoef145 (sect145 σ ell p e) k % 3 = 0)) :=
    List.filter_congr (fun k _ => by simp)
  rw [h4] at h3
  have h5 : (clean145 (sect145 σ ell p e)).Re.length = ((reps145 (sect145 σ ell p e)).filter
      (fun k => decide (mcoef145 (sect145 σ ell p e) k % 3 ≠ 0))).length := rfl
  have h6 : (clean145 (sect145 σ ell p e)).S.length = (reps145 (sect145 σ ell p e)).length := rfl
  unfold pairB145 pairZ145 pairC145 pairD145
  omega

theorem getLastD_removeAt145 : ∀ (L : List Bool) (j : Nat) (d : Bool), j + 1 < L.length →
    (removeAt j L).getLastD d = L.getLastD d
  | [], _, _, h => by simp at h
  | _ :: L, 0, _, h => by
    cases L with
    | nil => simp at h
    | cons b t => rfl
  | a :: L, j + 1, d, h => by
    show (a :: removeAt j L).getLastD d = (a :: L).getLastD d
    rw [List.getLastD_cons, List.getLastD_cons]
    exact getLastD_removeAt145 L j a (by simpa using h)

/-- Deleting an unread gate other than the output keeps the function. -/
theorem output_deleteGate145 (j : Nat) (c : Circuit) (hj : j + 1 < c.length) (h : noRefTo j c)
    (x : Nat → Bool) : circuitOutput (deleteGate j c) x = circuitOutput c x := by
  unfold circuitOutput
  rw [deleteGate_correct j x c (by omega) h]
  exact getLastD_removeAt145 _ _ _ (by rw [runCircuitAux_length]; exact hj)

theorem ports_cons145 (g : GateDef) (t : Circuit) (w : Wire) :
    ports145 (g :: t) w
      = ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)) + ports145 t w := by
  simp [ports145]

theorem noRefTo_of_ports145 (j : Nat) : ∀ c : Circuit, ports145 c (Wire.gate j) = 0 → noRefTo j c
  | [], _ => trivial
  | g :: t, h => by
    rw [ports_cons145] at h
    refine ⟨fun h1 => ?_, fun h2 => ?_, noRefTo_of_ports145 j t (by omega)⟩
    · rw [ite_eq_left h1] at h
      omega
    · rw [ite_eq_left h2] at h
      omega

theorem ports_removeAt_eq145 (w : Wire) : ∀ (c : Circuit) (j : Nat) (hj : j < c.length),
    ports145 c w = ports145 (removeAt j c) w
      + ((if c[j].lhs = w then 1 else 0) + (if c[j].rhs = w then 1 else 0))
  | [], _, h => by simp at h
  | g :: t, 0, _ => by
    show ports145 (g :: t) w = ports145 t w
      + ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0))
    rw [ports_cons145]
    omega
  | g :: t, j + 1, h => by
    have hj : j < t.length := by simpa using h
    show ports145 (g :: t) w = ports145 (g :: removeAt j t) w
      + ((if t[j].lhs = w then 1 else 0) + (if t[j].rhs = w then 1 else 0))
    rw [ports_cons145, ports_cons145, ports_removeAt_eq145 w t j hj]
    omega

theorem ports_filter_le145 (w : Wire) : ∀ c : Circuit,
    (c.filter (fun g => decide (g.lhs = w ∨ g.rhs = w))).length ≤ ports145 c w
  | [] => Nat.le_refl _
  | g :: t => by
    have ih := ports_filter_le145 w t
    rw [ports_cons145]
    by_cases h : g.lhs = w ∨ g.rhs = w
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons]
      have : 1 ≤ (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) := by
        rcases h with h | h <;> rw [ite_eq_left h] <;> omega
      omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      omega

theorem shiftDown_cases145 (j : Nat) (w : Wire) :
    (∃ i i', w = Wire.gate i ∧ shiftDownWire j w = Wire.gate i') ∨ shiftDownWire j w = w := by
  cases w with
  | inp k => exact Or.inr rfl
  | const b => exact Or.inr rfl
  | gate i =>
    refine Or.inl ⟨i, ?_⟩
    show ∃ i', Wire.gate i = Wire.gate i ∧
      (if i > j then Wire.gate (i - 1) else Wire.gate i) = Wire.gate i'
    split <;> exact ⟨_, rfl, rfl⟩

theorem shift_inp145 (j : Nat) (w : Wire) (u : Nat) :
    shiftDownWire j w = Wire.inp u ↔ w = Wire.inp u := by
  rcases shiftDown_cases145 j w with ⟨i, i', h1, h2⟩ | h
  · rw [h2, h1]
    exact ⟨fun h => Wire.noConfusion h, fun h => Wire.noConfusion h⟩
  · rw [h]

theorem ports_map_shift145 (j u : Nat) : ∀ c : Circuit,
    ports145 (c.map (shiftGate j)) (Wire.inp u) = ports145 c (Wire.inp u)
  | [] => rfl
  | g :: t => by
    rw [List.map_cons, ports_cons145, ports_cons145, ports_map_shift145 j u t]
    simp only [shiftGate, shift_inp145]

theorem privPairB_unpack145 (d : Circuit) (g : GateDef) (h : privPairB145 d g = true) :
    ∃ (a b c : Bool) (u v : Nat), g.fn = GateFn.andLike a b c ∧ g.lhs = Wire.inp u ∧
      g.rhs = Wire.inp v ∧ u ≠ v ∧ ports145 d (Wire.inp u) = 1 ∧ ports145 d (Wire.inp v) = 1 := by
  cases hfn : g.fn with
  | xorLike a => simp [privPairB145, hfn] at h
  | andLike a b c =>
    cases hl : g.lhs with
    | gate i => simp [privPairB145, hfn, hl] at h
    | const i => simp [privPairB145, hfn, hl] at h
    | inp u =>
      cases hr : g.rhs with
      | gate i => simp [privPairB145, hfn, hl, hr] at h
      | const i => simp [privPairB145, hfn, hl, hr] at h
      | inp v =>
        simp only [privPairB145, hfn, hl, hr, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨a, b, c, u, v, rfl, rfl, rfl, h.1.1, h.1.2, h.2⟩

theorem privPairB_shift145 (d : Circuit) (j : Nat) (g : GateDef) :
    privPairB145 d (shiftGate j g) = privPairB145 d g := by
  unfold privPairB145 shiftGate
  dsimp only
  rcases shiftDown_cases145 j g.lhs with ⟨i, i', h1, h2⟩ | h1
  · rw [h2, h1]
    cases g.fn <;> rfl
  · rcases shiftDown_cases145 j g.rhs with ⟨k, k', h3, h4⟩ | h3
    · rw [h1, h4, h3]
      cases g.fn <;> cases g.lhs <;> rfl
    · rw [h1, h3]

theorem removeAt_sublist145 {α : Type} : ∀ (j : Nat) (l : List α), (removeAt j l).Sublist l
  | 0, [] => List.Sublist.refl _
  | _ + 1, [] => List.Sublist.refl _
  | 0, a :: l => List.sublist_cons_self a l
  | j + 1, a :: l => List.Sublist.cons_cons a (removeAt_sublist145 j l)

theorem countP_le_three145 {α : Type} (p q r s : α → Bool) : ∀ L : List α,
    (∀ x ∈ L, p x = true → q x = true ∨ r x = true ∨ s x = true) →
    L.countP p ≤ L.countP q + L.countP r + L.countP s
  | [], _ => by simp
  | a :: L, h => by
    have ih := countP_le_three145 p q r s L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · rcases ha hp with h1 | h1 | h1 <;> simp only [h1, ite_true] <;> omega

/-- Every gate other than the output is read. -/
def LiveGates145 (c : Circuit) : Prop := ∀ j, j + 1 < c.length → 1 ≤ ports145 c (Wire.gate j)
