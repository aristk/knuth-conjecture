import KnuthConjecture.Network.Depend

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthSpectrum KnuthEquality

variable {σ τ ρ : State145} {n m : Net} {v u : List Bool} {i j : Nat}

/-- The selected coordinates for the primary names, up to free phases. -/
def Reads (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∀ i ∈ n.X, a i ∈ σ.S ∧ Same σ.Dom (n.port i) (coord (a i))

variable {a : Nat → Nat}

theorem Sources.reads (h : Sources σ.Dom (Input σ) n) : ∃ a, Reads σ n a := by
  have hex (i : Nat) : ∃ j, i ∈ n.X → j ∈ σ.S ∧ Same σ.Dom (n.port i) (coord j) := by
    by_cases hi : i ∈ n.X
    · obtain ⟨_, ⟨j, hj, rfl⟩, h1⟩ := h.input i hi
      exact ⟨j, fun _ => ⟨hj, h1⟩⟩
    exact ⟨0, fun h => (hi h).elim⟩
  exact ⟨fun i => Classical.choose (hex i), fun i => Classical.choose_spec (hex i)⟩

#print axioms Sources.reads

theorem Reads.nd (h : Reads σ n a) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (ht : ¬Fixed σ.Dom (target σ)) : (n.X.map a).Nodup := by
  apply nodup_map_on_gen145 a _ ho.run.lin.inputs
  intro i hi j hj he
  apply ho.distinct ht i hi j hj
  have hx := (h i hi).2
  rw [he] at hx
  exact hx.trans (h j hj).2.symm

#print axioms Reads.nd

/-- All directions invisible on the primary names are zero. -/
def Spans (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  Ann0_145 σ.Fp.length (n.X.map fun i => form σ (a i))

theorem Spans.length (h : Spans σ n a) : σ.Fp.length ≤ n.X.length := by
  have hl : ∀ w ∈ n.X.map (fun i => form σ (a i)), w.length = σ.Fp.length := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact length_form37 _ _ _
  simpa only [List.length_map] using length_ge_of_ann0_145 _ _ hl h

#print axioms Spans.length

theorem Reads.agree (h : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    {x y : Bits} (hx : σ.Dom x) (hy : σ.Dom y)
    (he : ∀ i ∈ n.X, x (a i) = y (a i)) : target σ x = target σ y := by
  exact hr.agree hx hy (fun i hi => (h i hi).2.agree hx hy (he i hi))

#print axioms Reads.agree

theorem Reads.period (h : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hv : v ∈ allMasks σ.Fp.length)
    (horth : ∀ w ∈ n.X.map (fun i => form σ (a i)), dotB w v = false) :
    IsPeriod37 σ.Fp.length (spec σ) v := by
  intro y hy
  rw [← point_spec, ← point_spec]
  have he : target σ (σ.point (xorM145 y v)) = target σ (σ.point y) := by
    apply h.agree hr (x := σ.point (xorM145 y v)) (y := σ.point y) ⟨_, rfl⟩ ⟨_, rfl⟩
    intro i hi
    have hl := mem_allMasks_iff145.mp hy
    simp only [State145.point, spanShift_chart37]
    rw [dotB_xorM_right145 _ y v (hl.trans (mem_allMasks_iff145.mp hv).symm)
      ((length_form37 _ _ _).trans hl.symm),
      horth _ (List.mem_map.mpr ⟨i, hi, rfl⟩), Bool.xor_false]
  rw [he]

#print axioms Reads.period

theorem Reads.span_or (h : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hi : Inst37 σ) (hx : 0 < n.X.length) :
    Spans σ n a ∨ (σ.Re.length + 2 ≤ 2 * σ.Fp.length →
      σ.Re.length + 2 = 2 * σ.Fp.length ∧ Balanced σ) := by
  by_cases hs : Spans σ n a
  · exact .inl hs
  right
  intro hk
  obtain ⟨v, hv, hort, hn⟩ : ∃ v ∈ allMasks σ.Fp.length,
      (∀ w ∈ n.X.map (fun i => form σ (a i)), dotB w v = false) ∧ v ≠ zerosM145 σ.Fp.length := by
    apply Classical.byContradiction
    intro hh
    exact hs (fun v hv ho => Classical.byContradiction (fun hne => hh ⟨v, hv, ho, hne⟩))
  have hp := h.period hr hv hort
  refine ⟨?_, critical_of_period hi hk hv hn hp⟩
  obtain ⟨i, hi'⟩ := List.exists_mem_of_length_pos hx
  have h11 := inst11_of_inst37 hi
  have hf := full h11 hi.noAux
  have hfreq := (mem_freq h11 _).mpr (List.mem_map.mpr ⟨a i, real_of_mem hi (h i hi').1, rfl⟩)
  obtain ⟨w, hw, hd⟩ : ∃ w ∈ freqs37 σ.Fp.length (spec σ), dotB w v = true := by
    apply Classical.byContradiction
    intro hh
    exact hn (hf _ hv (fun u hu => Bool.eq_false_iff.mpr (fun he => hh ⟨u, hu, he⟩)))
  have hb := period2f37 _ _ _ hv hp _ hfreq (hort _ (List.mem_map.mpr ⟨i, hi', rfl⟩)) w hw hd
  rw [full_rank hf, nc_eq h11] at hb
  omega

#print axioms Reads.span_or

theorem Reads.span (h : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hi : Inst37 σ) (hx : 0 < n.X.length)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length ∨
      σ.Re.length + 2 ≤ 2 * σ.Fp.length ∧ ¬Balanced σ) : Spans σ n a := by
  rcases h.span_or hr hi hx with hs | he
  · exact hs
  rcases hk with hk | ⟨hk, hn⟩
  · have := (he (by omega)).1
    omega
  exact (hn (he hk).2).elim

#print axioms Reads.span

end KnuthNet
