import KnuthConjecture.Foundations.CircuitPairCut
import KnuthConjecture.Small.KnuthMenuLemmas

set_option autoImplicit false
namespace KnuthDeltaOne
open KnuthMenu
open KnuthMenuLemmas
open L4GraphReducedMinimal

theorem asg3_eq_upd (i j k : Nat) (a b cc : Bool) :
    asg3 i j k a b cc = upd (upd (upd (fun _ => false) k cc) j b) i a := by
  funext t
  simp only [asg3, upd]

theorem popcount_asg3 (n i j k : Nat) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b cc : Bool) :
    popcountBelow n (asg3 i j k a b cc) = bn a + bn b + bn cc := by
  rw [asg3_eq_upd i j k a b cc]
  have h1 := popcountBelow_upd_lt n k hk cc (fun _ => false)
  have h2 := popcountBelow_upd_lt n j hj b (upd (fun _ => false) k cc)
  have h3 := popcountBelow_upd_lt n i hi a (upd (upd (fun _ => false) k cc) j b)
  have e2 : upd (fun _ => false) k cc j = false := by simp [upd, hjk]
  have e3 : upd (upd (fun _ => false) k cc) j b i = false := by simp [upd, hij, hik]
  rw [e2] at h2
  rw [e3] at h3
  rw [KnuthMenuLemmas.popcountBelow_false] at h1
  simp only [Bool.false_eq_true, ite_false] at h1 h2 h3
  simp only [bn]
  omega

theorem MOD_asg3 (r n i j k : Nat) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b cc : Bool) :
    MOD 3 r n (asg3 i j k a b cc) = decide ((bn a + bn b + bn cc) % 3 = r % 3) := by
  unfold MOD
  rw [popcount_asg3 n i j k hi hj hk hij hik hjk]

/-- Pair weights `w ≠ w'` in `{0,1,2}` are separated by the third bit. -/
theorem sep_weights (r w w' : Nat) (hw : w ≤ 2) (hw' : w' ≤ 2) (hne : w ≠ w') :
    ∃ cc : Bool, decide ((w + bn cc) % 3 = r % 3) ≠ decide ((w' + bn cc) % 3 = r % 3) := by
  by_cases h : w % 3 = r % 3 ∨ w' % 3 = r % 3
  · refine ⟨false, ?_⟩
    simp only [bn, Bool.false_eq_true, ite_false, Nat.add_zero]
    intro heq
    have := decide_eq_decide.mp heq
    rcases h with h | h
    · have := this.mp h; omega
    · have := this.mpr h; omega
  · refine ⟨true, ?_⟩
    simp only [bn, ite_true]
    intro heq
    have := decide_eq_decide.mp heq
    have hr : (w + 1) % 3 = r % 3 ∨ (w' + 1) % 3 = r % 3 := by omega
    rcases hr with hr | hr
    · have := this.mp hr; omega
    · have := this.mpr hr; omega

theorem only_reader {c : Circuit} {i p : Nat} (hdeg : inpOutDeg c i = 1)
    (hp : p < c.length) (hread : refsInpB (c.get ⟨p, hp⟩) i = true) :
    ∀ q (hq : q < c.length), q ≠ p → refsInpB (c.get ⟨q, hq⟩) i = false := by
  intro q hq hqp
  apply Classical.byContradiction
  intro hqr
  have hqr' : refsInpB (c.get ⟨q, hq⟩) i = true := by simpa using hqr
  have hmem : ∀ t (ht : t < c.length), refsInpB (c.get ⟨t, ht⟩) i = true →
      t ∈ inpReaders c i := by
    intro t ht hr
    refine List.mem_filter.2 ⟨List.mem_range.2 ht, ?_⟩
    rw [L4ActualGraphCounts.getD_eq_get_of_lt c t ht]
    exact hr
  have hpm := hmem p hp hread
  have hqm := hmem q hq hqr'
  have hqe : q ∈ (inpReaders c i).erase p := (List.mem_erase_of_ne hqp).2 hqm
  have hlen := List.length_erase_of_mem hpm
  have hpos := List.length_pos_of_mem hqe
  rw [inpReaders_length] at hlen
  omega

/-- **`δ = 1`**: every length-minimal circuit for `MOD 3 r n` (`n ≥ 4`,
    `n + r ≡ 0`) fires some menu restriction. -/
theorem menuWitness_delta_one (m r : Nat) (hm : 3 ≤ m) (hδ : (m + 1 + r) % 3 = 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) :
    MenuWitness (m + 1) r c := by
  apply Classical.byContradiction
  intro hno
  have hwf := hmin.wf
  have hcomp := hmin.computes
  have prof := MOD3_profile r (m + 1) (by omega)
  -- every input is read exactly once
  have hdeg : ∀ i, i < m + 1 → inpOutDeg c i = 1 := by
    intro i hi
    let c' := relabel (swapIdx i m) c
    have hwf' : WFFrom 0 c' := WFFrom_relabel _ 0 c hwf
    have hcomp' := computes_swap r (m + 1) i m hi (by omega) c hcomp
    have hmin' : LengthMinimalFor (MOD 3 r (m + 1)) c' :=
      lengthMinimalFor_of_same_length hmin hwf' hcomp' (relabel_length _ _)
    have hno' : ¬ MenuWitness (m + 1) r c' := fun h => hno (witness_of_swap h)
    have := (delta_one_structure hm hmin' hδ hno').1
    rwa [inpOutDeg_swap] at this
  -- gate 0 exists
  have h0 : 0 < c.length := by
    have := hdeg 0 (by omega)
    unfold inpOutDeg at this
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at this
    simp at this
  -- gate 0 reads two distinct inputs
  have hok := WFFrom_get 0 c hwf 0 h0
  have hnc := no_const_operand_of_lengthMinimal hmin prof h0
  have hin := no_extra_input_operand_of_lengthMinimal hmin prof h0
  have hdup := no_duplicate_operand_of_lengthMinimal hmin prof h0
  have hraw : ∀ w : Wire, wireRefOk 0 w → (∀ b, w ≠ Wire.const b) → ∃ t, w = Wire.inp t := by
    intro w hw hc
    cases w with
    | inp t => exact ⟨t, rfl⟩
    | gate q => simp [wireRefOk] at hw
    | const b => exact absurd rfl (hc b)
  obtain ⟨i, hl⟩ := hraw _ (by simpa using hok.1)
    (fun b hb => hnc (Or.inl ⟨b, hb⟩))
  obtain ⟨j, hr⟩ := hraw _ (by simpa using hok.2)
    (fun b hb => hnc (Or.inr ⟨b, hb⟩))
  have hi : i < m + 1 := hin.1 i hl
  have hj : j < m + 1 := hin.2 j hr
  have hij : i ≠ j := by
    intro h
    apply hdup
    rw [hl, hr, h]
  -- nobody else reads them
  have hreadi : refsInpB (c.get ⟨0, h0⟩) i = true := by
    unfold refsInpB; rw [hl]; simp
  have hreadj : refsInpB (c.get ⟨0, h0⟩) j = true := by
    unfold refsInpB; rw [hr]; simp
  have hother : ∀ q (hq : q < c.length), q ≠ 0 →
      refsInpB (c.get ⟨q, hq⟩) i = false ∧ refsInpB (c.get ⟨q, hq⟩) j = false :=
    fun q hq hq0 => ⟨only_reader (hdeg i hi) h0 hreadi q hq hq0,
      only_reader (hdeg j hj) h0 hreadj q hq hq0⟩
  -- a third coordinate
  obtain ⟨k, hk, hik, hjk⟩ : ∃ k, k < m + 1 ∧ i ≠ k ∧ j ≠ k := by
    by_cases h0i : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨0, by omega, fun h => h0i.1 h.symm, fun h => h0i.2 h.symm⟩
    · by_cases h1i : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, fun h => h1i.1 h.symm, fun h => h1i.2 h.symm⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  have hsep : ∀ (a b a' b' : Bool), bn a + bn b ≠ bn a' + bn b' →
      ∃ cc, MOD 3 r (m + 1) (asg3 i j k a b cc) ≠ MOD 3 r (m + 1) (asg3 i j k a' b' cc) := by
    intro a b a' b' hne
    obtain ⟨cc, hcc⟩ := sep_weights r (bn a + bn b) (bn a' + bn b')
      (by have := bn_le a; have := bn_le b; omega)
      (by have := bn_le a'; have := bn_le b'; omega) hne
    refine ⟨cc, ?_⟩
    rw [MOD_asg3 r (m + 1) i j k hi hj hk hij hik hjk,
      MOD_asg3 r (m + 1) i j k hi hj hk hij hik hjk]
    exact hcc
  exact pair_cut_three_cofactors_false c (by simpa [WF] using hwf) h0 (MOD 3 r (m + 1)) hcomp
    i j k (Ne.symm hij) (Or.inl hl) (Or.inr hr) hother
    false false false true true true
    (hsep _ _ _ _ (by simp [bn])) (hsep _ _ _ _ (by simp [bn])) (hsep _ _ _ _ (by simp [bn]))

/-- The menu step restricted to the `δ = 0` classes. -/
def MenuStepDeltaZero (n : Nat) : Prop :=
  ∀ (r : Nat), (n + r) % 3 ≠ 0 → ∀ (c : Circuit), LengthMinimalFor (MOD 3 r n) c →
    c.length < knuthK n r → MenuWitness n r c

theorem menuStep_of_delta_zero (n : Nat) (hn : 5 ≤ n) (h : MenuStepDeltaZero n) :
    MenuStep n := by
  intro r c hmin hlt
  by_cases hδ : (n + r) % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact menuWitness_delta_one m r (by omega) hδ c hmin
  · exact h r hδ c hmin hlt

/-- **Knuth's lower bound for every `n` needs the menu step only for `δ = 0`.** -/
theorem knuth_lower_all_of_delta_zero (h : ∀ n, 5 ≤ n → MenuStepDeltaZero n) :
    ∀ n, 3 ≤ n → KLower n :=
  knuth_lower_all_of_menu (fun n hn => menuStep_of_delta_zero n hn (h n hn))

end KnuthDeltaOne
