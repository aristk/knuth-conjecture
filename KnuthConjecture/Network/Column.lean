import KnuthConjecture.Network.Row

set_option autoImplicit false

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows} {q p : Nat}

theorem Square.identify (h : Square Y R) (hq : q ∈ Y) (hp : q ≠ p) :
    Detect (Y.erase q) (R.map (fun r => r.map (fun i => if i = q then p else i))) := by
  intro z hz he
  let x : Bits := fun i => z (if i = q then p else i)
  have hx : Supported Y x := by
    intro i hi
    have hn : i ≠ q := fun e => hi (e.symm ▸ hq)
    simpa [x, hn] using hz i (fun hm => hi (List.mem_of_mem_erase hm))
  have hzero : ∀ i, x i = false := by
    apply h.det x hx
    intro r hr
    have ht := he _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [par_map] at ht
    exact ht
  have heq : x = z := by
    funext i
    by_cases e : i = q
    · subst i
      rw [hz q h.cols.not_mem_erase]
      simpa [x, Ne.symm hp] using hzero p
    simp [x, e]
  rwa [heq] at hzero

#print axioms Square.identify

theorem Detect.clear (h : Detect Y R) {Q : List Nat} (hd : ∀ i ∈ Y, i ∉ Q) :
    Detect Y (R.map (fun r => r.filter (fun i => !Q.contains i))) := by
  intro z hz he
  have hkeep : (fun i => if !Q.contains i then z i else false) = z := by
    funext i
    by_cases hi : i ∈ Y
    · simp [hd i hi]
    simp [hz i hi]
  apply h z hz
  intro r hr
  have ht := he _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rwa [par_filter, hkeep] at ht

#print axioms Detect.clear

theorem Square.clear (h : Square Y R) {Q : List Nat} (hd : ∀ i ∈ Y, i ∉ Q) :
    Square Y (R.map (fun r => r.filter (fun i => !Q.contains i))) :=
  ⟨h.cols, by rw [List.length_map, h.size], h.det.clear hd⟩

#print axioms Square.clear

theorem Square.rename_inputs (h : Square Y R) {f : Nat → Nat} (hf : ∀ i, i ∈ Y → f i = i)
    (ho : ∀ i, i ∉ Y → f i ∉ Y) : Square Y (R.map (fun r => r.map f)) := by
  refine ⟨h.cols, by rw [List.length_map, h.size], ?_⟩
  intro z hz he
  have hkeep : (fun i => z (f i)) = z := by
    funext i
    by_cases hi : i ∈ Y
    · rw [hf i hi]
    exact (hz _ (ho i hi)).trans (hz i hi).symm
  apply h.det z hz
  intro r hr
  have ht := he _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rwa [par_map, hkeep] at ht

#print axioms Square.rename_inputs

end KnuthMatrix

namespace KnuthMatrix

/-- Select a square subsystem by adding one column at a time.
    The old square determines a unique direction with new coordinate one
    and all old row parities zero. Some remaining row detects it. -/
theorem Detect.extract {Y : List Nat} {R : Rows} (h : Detect Y R) (hy : Y.Nodup) :
    ∃ I J : Rows, R.Perm (I ++ J) ∧ Square Y I := by
  induction Y with
  | nil => exact ⟨[], R, .refl _, Square.nil⟩
  | cons q Y ih =>
    obtain ⟨hq, hY⟩ := List.nodup_cons.mp hy
    have ht : Detect Y R := h.subset (fun _ hi => List.mem_cons_of_mem _ hi)
    obtain ⟨I, J, hp, hi⟩ := ih ht hY
    obtain ⟨z, hz, he⟩ := hi.solve (fun r => parityOver r (unitDir q))
    let x := xorDir z (unitDir q)
    have hx : Supported (q :: Y) x :=
      (hz.mono (fun _ hm => List.mem_cons_of_mem q hm)).xor (support_unit List.mem_cons_self)
    have hxq : x q = true := by simp [x, xorDir, unitDir, hz q hq]
    have hxI : ∀ s ∈ I, parityOver s x = false := by
      intro s hs
      unfold x xorDir
      rw [parityOver_xor, he s hs, Bool.xor_self]
    obtain ⟨r, hr, hxr⟩ : ∃ r ∈ J, parityOver r x = true := by
      apply Classical.byContradiction
      intro hn
      have hzero : ∀ s ∈ R, parityOver s x = false := by
        intro s hs
        rcases List.mem_append.mp (hp.mem_iff.mp hs) with hs | hs
        · exact hxI s hs
        cases e : parityOver s x
        · rfl
        · exact False.elim (hn ⟨s, hs, e⟩)
      have hf := h x hx hzero q
      rw [hxq] at hf
      contradiction
    refine ⟨r :: I, J.erase r,
      hp.trans (((List.perm_cons_erase hr).append_left I).trans List.perm_middle),
      hy, congrArg Nat.succ hi.size, ?_⟩
    intro w hw hew
    have hwI : ∀ s ∈ I, parityOver s w = false :=
      fun s hs => hew s (List.mem_cons_of_mem _ hs)
    cases hwq : w q with
    | false =>
      apply hi.det w _ hwI
      intro i hm
      by_cases e : i = q
      · exact e.symm ▸ hwq
      exact hw i (by simp [e, hm])
    | true =>
      have hwx : w = x := by
        apply hi.det.eq _ (fun s hs => (hwI s hs).trans (hxI s hs).symm)
        intro i hm
        by_cases e : i = q
        · rw [e, hwq, hxq]
        have hn : i ∉ q :: Y := by simp [e, hm]
        exact (hw i hn).trans (hx i hn).symm
      have hwr := hew r List.mem_cons_self
      rw [hwx, hxr] at hwr
      contradiction

#print axioms Detect.extract

end KnuthMatrix
