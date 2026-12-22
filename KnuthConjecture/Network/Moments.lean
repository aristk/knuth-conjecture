import KnuthConjecture.Network.FanCount

set_option autoImplicit false

/-! # The constant and linear sign sums of a triangle-free list -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

def mix (s t : Sig) : Sig := fun x => xor (s x) (t x)

def amplitude (σ : State145) (s : Sig) : Int :=
  ((allMasks σ.Fp.length).map (fun y => signZ (s (σ.point y)))).sum

def Cancels (σ : State145) (s : Sig) := amplitude σ s % 3 = 0

variable {σ : State145} {s t : Sig} {i : Nat}

theorem Same.cancel (h : Same σ.Dom s t) : Cancels σ s ↔ Cancels σ t := by
  obtain ⟨b,hb⟩ := h.phase
  have he : amplitude σ s = signZ b * amplitude σ t := by
    unfold amplitude
    rw [← sum_map_mul_left_int]
    apply congrArg
    apply List.map_congr_left
    intro x _
    rw [hb (σ.point x) ⟨x,rfl⟩,signZ_xor]
  unfold Cancels
  rw [he]
  rcases signZ_pm b with he | he <;> rw [he] <;> simp <;> omega

theorem Cancels.flip {z : Bits} (hz : Shift σ z)
    (he : ∀ x, σ.Dom x → s x ≠ s (xorDir x z)) : Cancels σ s := by
  obtain ⟨v,hv,_,hm⟩ := chart_shift hz
  have hp := shift_perm145 _ v (mem_allMasks_iff145.mp hv)
  have hh := sum_map_perm_int145 (fun y => signZ (s (σ.point y))) hp
  rw [List.map_map] at hh
  have eq (y) (hy : y ∈ allMasks σ.Fp.length) :
      signZ (s (σ.point (xorM145 y v))) = -1 * signZ (s (σ.point y)) := by
    rw [hm y hy]
    have hn := he (σ.point y) ⟨y,rfl⟩
    revert hn
    cases s (σ.point y) <;> cases s (xorDir (σ.point y) z) <;> decide
  simp only [Function.comp_def] at hh
  rw [List.map_congr_left eq,sum_map_mul_left_int] at hh
  change -1 * amplitude σ s = amplitude σ s at hh
  unfold Cancels
  omega

theorem not_cancel_const (σ : State145) : ¬Cancels σ (fun _ => false) := by
  simp [Cancels,amplitude,signZ,sum_const_one145,length_allMasks145]
  have := two_pow_mod3 σ.Fp.length
  omega

private theorem target_mod (σ : State145) (y : List Bool) :
    signZ (target σ (σ.point y)) % 3 =
      (2 * (spec145 σ.Fp.length (spec σ) y * spec145 σ.Fp.length (spec σ) y) + (-1)) % 3 := by
  by_cases e : target σ (σ.point y) = true
  · rw [e]
    have := sq_emod3_zero145 _ ((point_spec _ _).mp e)
    simp [signZ]; omega
  rw [Bool.eq_false_iff.mpr e]
  have := sq_emod3_145 _ (mt (point_spec _ _).mpr e)
  simp [signZ]; omega

theorem target_cancel_eight (hi : Inst11 σ) (hm : σ.Re.length = 8) (hb : bias σ % 3 = 0) :
    Cancels σ (target σ) := by
  have he := sum_emod145 (allMasks σ.Fp.length) _ _ (fun y _ => target_mod σ y)
  rw [sum_map_add_int,sum_map_mul_left_int,parseval145] at he
  have hh := supp_sq_mod145 σ.Fp.length (spec σ)
  unfold bias at hb
  rw [supp_nc145,nc_eq hi,hm,ite_eq_right (fun e => e hb)] at hh
  have hc : ((allMasks σ.Fp.length).map (fun _ => (-1 : Int))).sum = -(2 ^ σ.Fp.length : Int) := by
    have := sum_map_mul_left_int (allMasks σ.Fp.length) (-1) (fun _ => 1)
    rw [sum_const_one145,length_allMasks145] at this
    simpa using this
  unfold Cancels amplitude
  rw [he,hc]
  have eq := Int.mul_emod ((2 : Int) ^ σ.Fp.length)
    (((allMasks σ.Fp.length).map (fun w => spec σ w * spec σ w)).sum) 3
  rw [hh] at eq
  omega

private theorem linear_conv (hi : Inst11 σ) (ht : TriangleFree σ) (hi' : i ∈ σ.Re) :
    conv37 σ.Fp.length (spec σ) (spec σ) (form σ i) % 3 =
      (2 * (bias σ * spec σ (form σ i))) % 3 := by
  let d := σ.Fp.length
  let t := form σ i
  let O := zerosM145 d
  let c := spec σ
  have h0 : O ∈ allMasks d := mem_allMasks_iff145.mpr (length_zerosM145 _)
  have hl : t.length = d := length_form37 _ _ _
  have hx : t ≠ O := KnuthChart.nonzero hi (hi.pre.realSub i hi')
  have hp (w) (hw : w ∈ allMasks d) : (c w * c (xorM145 t w)) % 3 =
      ((if w = O then c O * c t else 0) + (if w = t then c O * c t else 0)) % 3 := by
    by_cases h : w = O
    · rw [h,ite_eq_left rfl,ite_eq_right (Ne.symm hx),xorM_zerosM145 t d hl,Int.add_zero]
    by_cases e : w = t
    · rw [ite_eq_right h,ite_eq_left e,e,xorM_self145,hl,Int.zero_add,Int.mul_comm]
    rw [ite_eq_right h,ite_eq_right e,Int.zero_add,Int.zero_emod]
    by_cases hn : c w % 3 = 0
    · rw [Int.mul_emod,hn];simp
    have hv := (mem_freqs37 d c w).mpr ⟨mem_allMasks_iff145.mp hw,h,hn⟩
    have hk : c (xorM145 t w) % 3 = 0 := by
      apply Classical.byContradiction
      intro hno
      have hw' := mem_allMasks_iff145.mp hw
      have hlen := hl.trans hw'.symm
      have hne : xorM145 t w ≠ O := fun eq => e (eq_of_xorM_zeros145 t w hlen
        (by rw [hl];exact eq)).symm
      have hm := (mem_freqs37 d c (xorM145 t w)).mpr
        ⟨(length_xorM145 hlen).trans hl,hne,hno⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((mem_freq hi _).mp hv)
      obtain ⟨k,hk,hk'⟩ := List.mem_map.mp ((mem_freq hi _).mp hm)
      obtain ⟨p,hp,he⟩ := ht i hi' j hj k hk
      exact he ((form_pair σ i j k).mp hk'.symm p hp)
    rw [Int.mul_emod,hk];simp
  have he := sum_emod145 (allMasks d) _ _ hp
  rw [sum_map_add_int,sum_indicator_gen145 _ (nodup_allMasks145 d) O h0 (fun _ => c O * c t),
    sum_indicator_gen145 _ (nodup_allMasks145 d) t (mem_allMasks_iff145.mpr hl)
      (fun _ => c O * c t),← Int.two_mul] at he
  exact he

theorem target_cancel_coord (hi : Inst11 σ) (ht : TriangleFree σ) (hi' : i ∈ σ.Re)
    (hs : Same σ.Dom s (coord i)) : Cancels σ (mix (target σ) s) ↔ bias σ % 3 = 0 := by
  let d := σ.Fp.length
  let t := form σ i
  let l : Sig := fun x => xor (σ.x0 i) (x i)
  have he : Same σ.Dom l (coord i) := Same.of_phase (b := σ.x0 i) (fun _ _ => rfl)
  have hm : Same σ.Dom (mix (target σ) s) (mix (target σ) l) :=
    (Same.refl _ _).xor (hs.trans he.symm)
  rw [hm.cancel]
  let c := spec σ
  let k := conv37 d c c
  have hp (y) (_ : y ∈ allMasks d) : signZ (mix (target σ) l (σ.point y)) % 3 =
      (2 * (spec145 d k y * chiZ t y) + (-1) * chiZ t y) % 3 := by
    have hl : signZ (l (σ.point y)) = chiZ t y := by
      simp [l,State145.point,spanShift_chart37,chiZ,t]
    rw [mix,signZ_xor,hl,Int.mul_emod,target_mod,← Int.mul_emod,Int.add_mul,Int.mul_assoc,
      spec_mul37]
  have hs' := sum_emod145 (allMasks d) _ _ hp
  have hfreq := (mem_freq hi t).mpr (List.mem_map.mpr ⟨i,hi',rfl⟩)
  obtain ⟨hl,hn,hc⟩ := (mem_freqs37 d c t).mp hfreq
  have hne : t.any id = true := by
    cases e : t.any id
    · exact (hn (by rw [← hl]; exact (any_id_false_iff145 t).mp e)).elim
    rfl
  rw [sum_map_add_int,sum_map_mul_left_int,spec_coeff145 _ _ _ (mem_allMasks_iff145.mpr hl),
    sum_map_mul_left_int,sum_chiZ_allMasks t _ hl,ite_eq_left hne,Int.mul_zero,Int.add_zero] at hs'
  have eq : k t % 3 = 2 * (bias σ * c t) % 3 := linear_conv hi ht hi'
  unfold Cancels amplitude
  have cancel (a b : Int) (ha : a % 3 ≠ 0) : a * b % 3 = 0 ↔ b % 3 = 0 := by
    constructor
    · intro h
      rw [Int.mul_comm] at h
      exact mul_emod_zero37 b a h ha
    · intro h
      rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]
  have pow : (2 : Int) ^ d % 3 ≠ 0 := by have := two_pow_mod3 d; omega
  rw [hs', cancel 2 _ (by decide), cancel _ _ pow, eq,
    cancel 2 _ (by decide), Int.mul_comm, cancel _ _ hc]

#print axioms target_cancel_coord

#print axioms target_cancel_eight
#print axioms linear_conv

end KnuthNet
