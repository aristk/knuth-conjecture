import KnuthConjecture.Network.GateMasks

set_option autoImplicit false

/-! # Acceptance counts on the affine chart -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {m n p : Nat}

/-- A list covering the accepting points. -/
def Few (σ : State145) (m : Nat) : Prop :=
  ∃ L : List Bits, L.length ≤ m ∧ ∀ x, σ.Dom x → target σ x = true → x ∈ L

theorem Few.glue {l : Sig} (hi : Inst11 σ) (hl : BoolLinearForm l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (hf : Few (cut11 σ l p false) m) (ht : Few (cut11 σ l p true) n) :
    Few σ (m+n) := by
  obtain ⟨L, hl', hL⟩ := hf
  obtain ⟨T, ht', hT⟩ := ht
  refine ⟨L ++ T, by rw [List.length_append]; omega, fun x hx he => ?_⟩
  have hc : (cut11 σ l p (l x)).Dom x := (cut_dom11 hi hl hp ho _ _).mpr ⟨hx, rfl⟩
  have hv := (restriction_of_sub hi (X11.netCutSub hi hl hp ho _) x hc).2.trans he
  cases h : l x
  · rw [h] at hc hv
    exact List.mem_append_left _ (hL _ hc hv)
  · rw [h] at hc hv
    exact List.mem_append_right _ (hT _ hc hv)

theorem chart_size (hi : Inst11 σ) (L : List Bits) (h : ∀ x, σ.Dom x → x ∈ L) :
    2 ^ σ.Fp.length ≤ L.length := by
  let code x := σ.Fp.map (xorDir σ.x0 x)
  rw [← length_allMasks145, ← List.length_map code (as := L)]
  apply nodup_length_le_gen145 _ _ (nodup_allMasks145 _)
  intro w hw
  let M := σ.Fp.map (form σ)
  have size (a) (ha : a ∈ M) : a.length = σ.Fp.length := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact length_form37 _ _ _
  have full : Ann0_145 σ.Fp.length M :=
    ann0_forms37 σ.Fp σ.Fp σ.dir hi.pre.chart (fun _ hf => hf)
  obtain ⟨y, _, he⟩ := phi_surj145 _ M size full (List.length_map _) hw
  refine List.mem_map.mpr ⟨σ.point y, h _ ⟨y, rfl⟩, ?_⟩
  rw [← he, phi145, show M = σ.Fp.map (form σ) from rfl, List.map_map]
  apply List.map_congr_left
  intro j _
  simp [State145.point, xorDir, spanShift_chart37, form]

theorem Few.no_anti (h : Few σ m) (hi : Inst11 σ) (hs : 2*m < 2^σ.Fp.length) : ¬Anti σ := by
  obtain ⟨L, hl, hf⟩ := h
  rintro ⟨z, hz, he⟩
  have hcov (x) (hx : σ.Dom x) : x ∈ L ++ L.map (fun y => xorDir y z) := by
    cases hv : target σ x
    · have h' := he x hx
      rw [hv, Bool.false_xor] at h'
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨_, hf _ (dom_translate hx hz) h', xorDir_xor_right x z⟩)
    exact List.mem_append_left _ (hf _ hx hv)
  have := chart_size hi _ hcov
  rw [List.length_append, List.length_map] at this
  omega

#print axioms Few.no_anti

end KnuthNet
