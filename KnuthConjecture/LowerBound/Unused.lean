import KnuthConjecture.LowerBound.Cost

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- The pivot exchange into the other coordinates leaves no pivot outside them. -/
theorem no_unused_pivot11 {τ : State145} (h : τ.Pre) {k : Nat} (hk : k ∈ τ.Re)
    (hv : referencesInput τ.c k = false) (ha : τ.Accepting)
    {F : List Nat} {dir : Nat → Nat → Bool} (hc : DirectionChart F dir)
    (hs : ∀ x0 y, CosetPts x0 (chartDirs F dir) y ↔ CosetPts x0 (chartDirs τ.Fp τ.dir) y)
    (hm : Max145 F dir (τ.S.erase k)) : k ∉ F := by
  intro hp
  have hz := hm k hp (fun he => ((List.Nodup.mem_erase_iff h.Snodup).mp he).1 rfl)
  obtain ⟨x, hx, ho⟩ := (State145.accepting_dom τ).mp ha
  let y := xorDir x (dir k)
  have hy : τ.Dom y := by
    apply (hs τ.x0 y).mp
    obtain ⟨m, he⟩ := (hs τ.x0 x).mpr hx
    obtain ⟨n, hn⟩ := inDirectionSpan_of_mem (chartDirs F dir) (dir k)
      (List.mem_map.mpr ⟨k, hp, rfl⟩)
    obtain ⟨l, hl⟩ := spanShift_xor (chartDirs F dir) m n
    refine ⟨l, ?_⟩
    funext i
    simp only [y, he, hl, hn, xorDir, Bool.xor_assoc]
  have heq : ∀ i ∈ τ.S, i ≠ k → y i = x i := by
    intro i hi hik
    simp [y, xorDir, hz i ((List.mem_erase_of_ne hik).mpr hi)]
  have hyk : y k = !(x k) := by
    simp [y, xorDir, hc.coordinate k hp k hp, unitDir]
  have hoy : circuitOutput τ.c y = true := by
    refine (circuitOutput_congr37 τ.c y x ?_).trans ho
    intro i hi
    exact heq i (h.covers i hi) (fun e => Bool.false_ne_true (hv.symm.trans (e ▸ hi)))
  have hw : wsumOver τ.sign (τ.Re.erase k) y = wsumOver τ.sign (τ.Re.erase k) x := by
    unfold wsumOver
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    obtain ⟨hne, hr⟩ := (List.Nodup.mem_erase_iff h.Renodup).mp hi
    simp only [wcontrib, heq i (h.realSub i hr) hne]
  rw [h.output hx, GMOD3, decide_eq_true_eq, wsumOver_erase_eq _ _ k hk] at ho
  rw [h.output hy, GMOD3, decide_eq_true_eq, wsumOver_erase_eq _ _ k hk, hw] at hoy
  have hb : 1 ≤ (if τ.sign k then 2 else 1 : Nat) ∧
      (if τ.sign k then 2 else 1 : Nat) ≤ 2 := by split <;> omega
  unfold wcontrib at ho hoy
  rw [hyk] at hoy
  by_cases hxk : x k = true <;> simp [hxk] at ho hoy <;> omega

/-- Projection preserves the entire chart domain up to a change of basis. -/
theorem erase_aux11 {σ τ : State145} (hσ : Inst11 σ) (hτ : Inst11 τ)
    (hS : σ.S = τ.S) (hF : σ.Fp = τ.Fp) (hd : σ.dir = τ.dir)
    {k : Nat} (hkS : k ∈ σ.S) (hk : k ∉ σ.Re) (hR : k ∈ τ.Re)
    (hu : referencesInput σ.c k = false) (hv : referencesInput τ.c k = false)
    (ha : τ.Accepting) :
    ∃ ω : State145, Inst11 ω ∧ ω.c = σ.c ∧ ω.Fp.length = σ.Fp.length ∧
      ω.S = σ.S.erase k ∧ ω.Re = σ.Re ∧ phi11 ω = phi11 σ + 6 ∧
      vWeight37 ω = vWeight37 σ ∧ (∀ x, ω.Dom x ↔ σ.Dom x) := by
  have h := hσ.pre
  obtain ⟨F, dir, hc, hs, hl, hm, hmax, _⟩ :=
    exists_max145 [] (σ.S.erase k) (by simp) _ σ.Fp σ.dir rfl h.chart
      (fun _ _ _ _ hk => by cases hk)
  have hkF : k ∉ F := no_unused_pivot11 hτ.pre hR hv ha hc
    (by rw [← hF, ← hd]; exact hs) (by rw [← hS]; exact hmax)
  have hFS : ∀ q ∈ F, q ∈ σ.S.erase k := by
    intro q hq
    rcases hm q hq with hp | hp
    · exact (List.mem_erase_of_ne (fun e : q = k => hkF (e ▸ hq))).mpr (h.pivotsSub q hp)
    · exact hp
  have hr : ∀ i ∈ σ.Re, i ∈ σ.S.erase k := fun i hi =>
    (List.mem_erase_of_ne (fun e : i = k => hk (e ▸ hi))).mpr (h.realSub i hi)
  have hu' : ∀ i, referencesInput σ.c i = true → i ≠ k := by
    intro i hi e
    rw [e, hu] at hi
    exact Bool.false_ne_true hi
  let ω : State145 := { σ with S := σ.S.erase k, Fp := F, dir := dir }
  have hp : ω.Pre := by
    refine ⟨h.wf, h.Snodup.erase k, h.Renodup, hr, ?_, hc, hFS, ?_⟩
    · exact fun i hi => (List.mem_erase_of_ne (hu' i hi)).mpr (h.covers i hi)
    · exact (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (fun y hy => h.output ((hs _ y).mp hy))
  refine ⟨ω, ⟨hp, ?_, ?_⟩, rfl, hl, rfl, rfl, ?_, ?_, hs σ.x0⟩
  · intro i hi
    refine (zeroCol_false145 F dir i).mp ?_
    rw [zeroCol_same145 σ.Fp F σ.dir dir h.chart hc hs]
    exact (zeroCol_false145 _ _ _).mpr (hσ.nonzero i (List.mem_of_mem_erase hi))
  · intro i hi j hj hij
    refine Classical.byContradiction (fun hne => ?_)
    have he : colEq145 F dir i j = true :=
      (colEq_true145 _ _ _ _).mpr (fun q hq => Classical.byContradiction (fun hn => hne ⟨q, hq, hn⟩))
    rw [colEq_same145 σ.Fp F σ.dir dir h.chart hc hs] at he
    obtain ⟨q, hq, hn⟩ := hσ.distinct i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj) hij
    exact hn ((colEq_true145 _ _ _ _).mp he q hq)
  · have hle := nodup_length_le145 _ _ h.Renodup hr
    have hlen := List.length_erase_of_mem hkS
    have hpos := List.length_pos_of_mem hkS
    simp only [phi11, aux145, ω, hl]
    omega
  · unfold vWeight37
    apply congrArg (σ.c.length + ·)
    refine nodup_length_eq145 _ _ ((h.Snodup.erase k).filter _) (h.Snodup.filter _) (fun a => ?_)
    rw [List.mem_filter, List.mem_filter]
    exact ⟨fun ha => ⟨List.mem_of_mem_erase ha.1, ha.2⟩,
      fun ha => ⟨(List.mem_erase_of_ne (hu' a ha.2)).mpr ha.1, ha.2⟩⟩
