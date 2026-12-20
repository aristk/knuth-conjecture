import KnuthConjecture.Network.Kernel

set_option autoImplicit false

/-! # Rank from linear tests controlling a Boolean answer -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthSpectrum KnuthEquality

variable {σ : State145} {L : List Sig} {i : Nat} {s t : Sig}

/-- The common kernel of the forms consists of periods. -/
structure Controls (σ : State145) (L : List Sig) : Prop where
  linear : ∀ l ∈ L, BoolLinearForm l
  period : ∀ z, Shift σ z → (∀ l ∈ L, l z = false) →
    ∀ x, σ.Dom x → target σ x = target σ (xorDir x z)

theorem Controls.ann (h : Controls σ L) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (ha : ¬Balanced σ ∨ ∃ i ∈ σ.Re, coord i ∈ L) :
    Ann0_145 σ.Fp.length (L.map (fun l => (chartDirs σ.Fp σ.dir).map l)) := by
  let B := chartDirs σ.Fp σ.dir
  let M := L.map (fun l => B.map l)
  have hr : Ann0_145 σ.Fp.length M := by
    intro v hv horth
    apply Classical.byContradiction
    intro hn
    let z := spanShift B v
    have hz : Shift σ z := ⟨v, by funext k; simp [z, B]⟩
    have hem (l) (hm : l ∈ L) : l z = false := by
      rw [show z = spanShift B v from rfl, linear_dot11 (h.linear l hm)]
      exact horth _ (List.mem_map.mpr ⟨l, hm, rfl⟩)
    have hp : IsPeriod37 σ.Fp.length (spec σ) v := by
      intro y hy
      rw [← point_spec, ← point_spec]
      have he : σ.point (xorM145 y v) = xorDir (σ.point y) z := by
        funext j
        simp only [State145.point, xorDir, z, B, spanShift_chart37]
        rw [dotB_xorM_right145 _ y v ((mem_allMasks_iff145.mp hy).trans
          (mem_allMasks_iff145.mp hv).symm)
          ((length_form37 _ _ _).trans (mem_allMasks_iff145.mp hy).symm), Bool.xor_assoc]
      rw [he, ← h.period z hz hem (σ.point y) ⟨y, rfl⟩]
    have hb := critical_of_period hi (by omega) hv hn hp
    obtain ⟨i, hi', hm⟩ := ha.resolve_left (fun hn => hn hb)
    have h11 := inst11_of_inst37 hi
    have hf := full h11 hi.noAux
    have hfreq := (mem_freq h11 _).mpr (List.mem_map.mpr ⟨i, hi', rfl⟩)
    obtain ⟨w, hw, hd⟩ : ∃ w ∈ freqs37 σ.Fp.length (spec σ), dotB w v = true := by
      apply Classical.byContradiction
      intro he
      exact hn (hf _ hv (fun u hu => Bool.eq_false_iff.mpr (fun e => he ⟨u, hu, e⟩)))
    have hh : dotB (form σ i) v = false := by rw [← spanShift_chart37]; exact hem _ hm
    have bound := period2f37 _ _ _ hv hp _ hfreq hh w hw hd
    rw [full_rank hf, nc_eq h11] at bound
    omega
  exact hr

theorem Controls.rank (h : Controls σ L) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (ha : ¬Balanced σ ∨ ∃ i ∈ σ.Re, coord i ∈ L) :
    σ.Fp.length ≤ L.length := by
  let B := chartDirs σ.Fp σ.dir
  let M := L.map (fun l => B.map l)
  have hl : ∀ w ∈ M, w.length = σ.Fp.length := by
    intro w hw
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
    simp [B, chartDirs]
  have hr := h.ann hi hk ha
  have := length_ge_of_ann0_145 _ M hl hr
  simpa [M] using this

theorem Controls.rank_succ (h : Controls σ L) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hi' : i ∈ σ.Re) :
    σ.Fp.length ≤ L.length + 1 := by
  have hh : Controls σ (coord i :: L) := by
    refine ⟨?_, fun z hz he => h.period z hz (fun l hl => he _ (List.mem_cons_of_mem _ hl))⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact coordinateEvaluation_boolLinear _
    exact h.linear _ hl
  exact hh.rank hi hk (.inr ⟨i, hi', List.mem_cons_self⟩)

#print axioms Controls.rank_succ

theorem linear_xor (hs : BoolLinearForm s) (ht : BoolLinearForm t) :
    BoolLinearForm (fun x => xor (s x) (t x)) :=
  ⟨by simp [hs.zero, ht.zero], by intro x y; rw [hs.map_xor, ht.map_xor, xor_exchange]⟩

end KnuthNet
