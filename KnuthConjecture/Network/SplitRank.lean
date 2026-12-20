import KnuthConjecture.Network.FourSupport

set_option autoImplicit false

/-! # Bounding the rank with two complementary lists of reads -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {L F : List Nat} {e z : Bits} {c : Nat}

theorem rank_le (h : Inst11 σ)
    (hs : ∀ z, Shift σ z → (∀ i ∈ L, z i = false) → z = fun _ => false) :
    σ.Fp.length ≤ L.length := by
  have ha := ann0_forms37 σ.Fp L σ.dir h.pre.chart (by
    intro v hv p _
    have hz : Shift σ (spanShift (chartDirs σ.Fp σ.dir) v) := ⟨v, by funext t; simp⟩
    exact congrFun (hs _ hz hv) p)
  have hl : ∀ w ∈ L.map (form σ), w.length = σ.Fp.length := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact length_form37 _ _ _
  simpa only [List.length_map] using length_ge_of_ann0_145 _ _ hl ha

/-- After fixing F, each read either vanishes, agrees with a read
    of the other color, or agrees with a single additional name c. -/
def SplitReads (σ : State145) (F L : List Nat) (e : Bits) (c : Nat) : Prop :=
  ∀ x ∈ L, (∀ z, Shift σ z → (∀ i ∈ F, z i = false) → z x = false) ∨
    (∃ y ∈ L, e x ≠ e y ∧ ∀ z, Shift σ z → (∀ i ∈ F, z i = false) → z x = z y) ∨
    (∀ z, Shift σ z → (∀ i ∈ F, z i = false) → z x = z c)

/-- Either color, together with F, suffices up to one more name.
    If one color needs the extra name, the other already contains it
    modulo F. -/
theorem SplitReads.rank (hr : SplitReads σ F L e c) (h : Inst11 σ)
    (hs : ∀ z, Shift σ z → (∀ i ∈ F, z i = false) → (∀ i ∈ L, z i = false) →
      z = fun _ => false) :
    2 * σ.Fp.length ≤ 2 * F.length + L.length + (if c ∈ F then 0 else 1) := by
  let B (b : Bool) := F ++ L.filter (fun i => e i == b)
  have len : (B true).length + (B false).length = 2 * F.length + L.length := by
    have := length_filter_not145 (fun i => e i) L
    simp [B]
    omega
  have data (b : Bool) (z : Bits) (he : ∀ i ∈ B b, z i = false) :
      (∀ i ∈ F, z i = false) ∧ (∀ i ∈ L, e i = b → z i = false) :=
    ⟨fun i hi => he i (List.mem_append_left _ hi), fun i hi hi' =>
      he i (List.mem_append_right _ (List.mem_filter.mpr ⟨hi, beq_iff_eq.mpr hi'⟩))⟩
  have span (b : Bool) (z : Bits) (hz : Shift σ z) (he : ∀ i ∈ B b, z i = false)
      (hex : ∀ x ∈ L, e x ≠ b →
        (∀ u, Shift σ u → (∀ i ∈ F, u i = false) → u x = u c) → z c = false) :
      z = fun _ => false := by
    obtain ⟨hf, hb⟩ := data b z he
    apply hs z hz hf
    intro x hx
    by_cases hxb : e x = b
    · exact hb _ hx hxb
    rcases hr x hx with hh | ⟨y, hy, hxy, hh⟩ | hh
    · exact hh _ hz hf
    · exact (hh _ hz hf).trans (hb _ hy ((Bool.eq_not_of_ne hxy.symm).trans
        (Bool.eq_not_of_ne (Ne.symm hxb)).symm))
    exact (hh _ hz hf).trans (hex _ hx hxb hh)
  have extra (b : Bool) : σ.Fp.length ≤ (B b).length + (if c ∈ F then 0 else 1) := by
    split
    next hc =>
      rw [Nat.add_zero]
      exact rank_le h fun z hz he => span b z hz he (fun _ _ _ _ => (data _ _ he).1 c hc)
    next =>
      apply rank_le (L := c :: B b) h
      intro z hz he
      exact span b z hz (fun _ ht => he _ (List.mem_cons_of_mem _ ht))
        (fun _ _ _ _ => he _ List.mem_cons_self)
  obtain ⟨b, hb⟩ : ∃ b, σ.Fp.length ≤ (B b).length := by
    by_cases hh : ∃ x ∈ L, ∀ u, Shift σ u → (∀ i ∈ F, u i = false) → u x = u c
    · obtain ⟨x, hx, hc⟩ := hh
      refine ⟨e x, rank_le h ?_⟩
      intro z hz he
      obtain ⟨hf, hx'⟩ := data _ _ he
      exact span _ z hz he fun _ _ _ _ => (hc z hz hf).symm.trans (hx' x hx rfl)
    exact ⟨true, rank_le h fun z hz he =>
      span _ z hz he fun x hx _ hx' => (hh ⟨x, hx, hx'⟩).elim⟩
  have := extra (!b)
  cases b <;> simp only [Bool.not_false, Bool.not_true] at this hb <;> omega

#print axioms SplitReads.rank

end KnuthChart
