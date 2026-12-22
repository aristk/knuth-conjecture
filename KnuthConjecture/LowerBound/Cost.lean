import KnuthConjecture.Charts.V14over5Equation
import KnuthConjecture.LowerBound.Affine

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- The grouping operation preserves dimension and never increases `G + U`.
    `K` can name any of the read coordinates which became constants. -/
theorem clean11 {σ : State145} (h : σ.Pre) (K : List Nat) (hK : K.Nodup)
    (hr : ∀ i ∈ K, referencesInput σ.c i = true)
    (hz : ∀ i ∈ K, zeroCol145 σ.Fp σ.dir i = true) :
    Inst11 (clean145 σ) ∧ (clean145 σ).Fp = σ.Fp ∧
      vWeight37 (clean145 σ) + K.length ≤ vWeight37 σ := by
  refine ⟨⟨clean145_pre h, clean145_nonzero, clean145_distinct⟩, rfl, ?_⟩
  have hlen : (clean145 σ).c.length = σ.c.length := subCircuit_length145 _ _
  have := reads_clean145 h K hK hr hz
  unfold vWeight37
  omega

theorem inst_clean11 {σ : State145} (h : σ.Pre) : Inst11 (clean145 σ) :=
  (clean11 h [] .nil (by simp) (by simp)).1

theorem weight_clean11 {σ : State145} (h : σ.Pre) : vWeight37 (clean145 σ) ≤ vWeight37 σ :=
  (clean11 h [] .nil (by simp) (by simp)).2.2

abbrev Signal11 := (Nat → Bool) → Bool

/-- One of the two parallel sections, after grouping. -/
def cut11 (σ : State145) (l : Signal11) (p : Nat) (b : Bool) : State145 :=
  clean145 (sect145 σ l p b)

/-- Costs are signed; fixing a group can increase the potential. -/
def cost11 (σ : State145) (l : Signal11) (p : Nat) (b : Bool) : Int :=
  phi11 σ - phi11 (cut11 σ l p b)

theorem cut_inst11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat} (hp : p ∈ σ.Fp)
    (b : Bool) : Inst11 (cut11 σ l p b) :=
  inst_clean11 (sect145_pre hi.pre l hp b)

theorem cut_dim11 {σ : State145} (l : Signal11) {p : Nat} (hp : p ∈ σ.Fp) (b : Bool) :
    (cut11 σ l p b).Fp.length + 1 = σ.Fp.length := by
  change (σ.Fp.erase p).length + 1 = _
  rw [List.length_erase_of_mem hp]
  have := List.length_pos_of_mem hp
  omega

theorem cut_dom11 {σ : State145} (hi : Inst11 σ) {l : Signal11} (hl : BoolLinearForm l)
    {p : Nat} (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (b : Bool) (x : Nat → Bool) :
    (cut11 σ l p b).Dom x ↔ σ.Dom x ∧ l x = b :=
  sect145_dom hi.pre.chart hl hp ho b x

theorem cut_weight11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) : vWeight37 (cut11 σ l p b) ≤ vWeight37 σ :=
  weight_clean11 (sect145_pre hi.pre l hp b)

theorem phi_even11 (σ : State145) : phi11 σ % 2 = 0 := by
  unfold phi11
  omega

theorem cost_even11 (σ : State145) (l : Signal11) (p : Nat) (b : Bool) :
    cost11 σ l p b % 2 = 0 := by
  have h := phi_even11 σ
  have h' := phi_even11 (cut11 σ l p b)
  unfold cost11
  omega

/-- The collision table of Lemma `cost`. A surviving pair of real coordinates
    saves two, a cancelling pair costs two, and either kind of collision with
    an auxiliary form saves six. -/
theorem cost_exact11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) :
    let P := sect145 σ l p b
    cost11 σ l p b = 6 - 2 * (hOne145 P : Int)
      - 6 * ((hZero145 P : Int) + (pairC145 P).length + (pairD145 P).length)
      + 2 * (((pairZ145 P).length : Int) - (pairB145 P).length) := by
  have hc := section_counts_distinct145 hi.pre hi.distinct (ell := l) hp b
  have hr := nodup_length_le145 _ _ hi.pre.Renodup hi.pre.realSub
  have hm : (cut11 σ l p b).Re.length ≤ (cut11 σ l p b).S.length := List.length_filter_le _ _
  have hf := cut_dim11 l hp b
  dsimp only
  unfold cost11 phi11 aux145
  unfold cut11 at *
  omega

/-- Only the two kinds of real pairs change their contribution when switching
    phase. The other terms of the exact formula are definitionally unchanged. -/
theorem cost_pair11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) :
    let P := sect145 σ l p b
    cost11 σ l p b + cost11 σ l p (!b) = 12 - 4 * (hOne145 P : Int)
      - 12 * ((hZero145 P : Int) + (pairC145 P).length + (pairD145 P).length) := by
  have hz := pairZ_swap_distinct145 hi.pre hi.distinct l hp b
  have hb := pairZ_swap_distinct145 hi.pre hi.distinct l hp (!b)
  rw [Bool.not_not] at hb
  have h := cost_exact11 hi l hp (!b)
  dsimp only at h ⊢
  rw [hz, ← hb] at h
  rw [cost_exact11 hi l hp b]
  have h1 : hOne145 (sect145 σ l p (!b)) = hOne145 (sect145 σ l p b) := rfl
  have h0 : hZero145 (sect145 σ l p (!b)) = hZero145 (sect145 σ l p b) := rfl
  have hC : pairC145 (sect145 σ l p (!b)) = pairC145 (sect145 σ l p b) := rfl
  have hD : pairD145 (sect145 σ l p (!b)) = pairD145 (sect145 σ l p b) := rfl
  rw [h1, h0, hC, hD] at h
  omega

theorem cost_avg11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat} (hp : p ∈ σ.Fp)
    (b : Bool) : cost11 σ l p b + cost11 σ l p (!b) ≤ 12 := by
  have h := cost_pair11 hi l hp b
  dsimp only at h
  omega

/-- A column that the equation kills saves its entire old contribution. -/
theorem cost_col11 {σ : State145} (hi : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) {i : Nat} (hiS : i ∈ σ.S)
    (hz : zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i = true) :
    cost11 σ l p b + cost11 σ l p (!b) ≤ if i ∈ σ.Re then 8 else 0 := by
  have h := cost_pair11 hi l hp b
  dsimp only at h
  split
  · rename_i hr
    have h1 : 0 < hOne145 (sect145 σ l p b) :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hr, hz⟩)
    omega
  · rename_i hr
    have h0 : 0 < hZero145 (sect145 σ l p b) := by
      unfold hZero145
      apply List.length_pos_of_mem (a := i)
      exact List.mem_filter.mpr ⟨hiS, by simp only [sect145, hz]; simp [hr]⟩
    omega

def input11 (i : Nat) : Signal11 := fun x => x i

theorem cut_zero11 {σ : State145} {i p : Nat} (hpi : σ.dir p i = true) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) i = true := by
  rw [zeroCol_true145]
  intro q _
  unfold pivotDirection input11
  split
  · rename_i hq
    simp [xorDir, hq, hpi]
  · rename_i hq
    exact Bool.eq_false_iff.mpr hq

/-- Lemma `cost` for an input, including a group with constant sum. -/
theorem cost_input11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hp : p ∈ σ.Fp) (hpi : σ.dir p i = true) (b : Bool) :
    cost11 σ (input11 i) p b + cost11 σ (input11 i) p (!b) ≤
      if i ∈ σ.Re then 8 else 0 :=
  cost_col11 hi _ hp b hiS (cut_zero11 hpi)

/-- A constant-sum group can be fixed for free, also after earlier cuts. -/
theorem fix_aux11 {σ : State145} (hi : Inst11 σ) {i : Nat} (hiS : i ∈ σ.S)
    (hiR : i ∉ σ.Re) :
    ∃ p ∈ σ.Fp, σ.dir p i = true ∧ ∃ b, cost11 σ (input11 i) p b ≤ 0 := by
  obtain ⟨p, hp, ho⟩ := hi.nonzero i hiS
  refine ⟨p, hp, ho, ?_⟩
  have h := cost_input11 hi hiS hp ho false
  rw [ite_eq_right hiR] at h
  by_cases h1 : cost11 σ (input11 i) p false ≤ 0
  · exact ⟨false, h1⟩
  · exact ⟨!false, by omega⟩

/-- A counterexample minimal in the order of `Lt11`. -/
structure Min11 (σ : State145) : Prop where
  inst : Inst11 σ
  bad : 12 ≤ pot11 σ
  ih : ∀ τ : State145, Inst11 τ → Lt11 τ σ → pot11 τ ≤ 11

/-- Rule 1 on a genuine restriction. -/
theorem Min11.loss {σ τ : State145} (h : Min11 σ) (ht : Inst11 τ)
    (hf : τ.Fp.length < σ.Fp.length) :
    (vWeight37 σ : Int) - vWeight37 τ < phi11 σ - phi11 τ :=
  rule1_11 h.bad h.ih ht (.inl hf)

theorem Min11.cost_pos {σ : State145} (h : Min11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) : 0 < cost11 σ l p b := by
  have hdim := cut_dim11 l hp b
  have h1 := h.loss (cut_inst11 h.inst l hp b) (by omega)
  have h2 := cut_weight11 h.inst l hp b
  unfold cost11
  omega

/-- L454-459: every group of the minimal counterexample has nonconstant sum. -/
theorem no_aux11 {σ : State145} (h : Min11 σ) : aux145 σ = 0 := by
  have hs : ∀ i ∈ σ.S, i ∈ σ.Re := by
    intro i hiS
    apply Classical.byContradiction
    intro hiR
    obtain ⟨p, hp, _, b, hb⟩ := fix_aux11 h.inst hiS hiR
    exact (Int.not_le.mpr (h.cost_pos _ hp b)) hb
  exact Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ h.inst.pre.Snodup hs)

theorem Min11.real {σ : State145} (h : Min11 σ) : Inst37 σ :=
  inst37_of_inst11 h.inst (accepting11 h.inst h.bad) (no_aux11 h)

/-- The minimum has at least one gate, two read inputs and weight at least three. -/
theorem Min11.size {σ : State145} (h : Min11 σ) :
    1 ≤ σ.c.length ∧ 2 ≤ reads145 σ ∧ 3 ≤ vWeight37 σ ∧ 16 ≤ phi11 σ := by
  have hp := h.bad
  have he := pot11_eq_pot37 (no_aux11 h)
  obtain ⟨_, hg, hu, hv, _⟩ := q12_37 σ h.real (by omega)
  have heven := phi_even11 σ
  unfold pot11 at hp
  exact ⟨hg, hu, hv, by omega⟩
