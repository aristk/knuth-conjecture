import KnuthConjecture.Network.Matrix

set_option autoImplicit false

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows}

private theorem supported_shift (Y : List Nat) (u : List Bool) :
    Supported Y (spanShift (Y.map unitDir) u) :=
  fun i hi => spanShift_false_of_all37 i _ _ (unitDirs_notouch Y i hi)

#print axioms supported_shift

private theorem parity_shift (r : Row) : ∀ (D : List Bits) (u : List Bool),
    parityOver r (spanShift D u) = dotB (D.map (parityOver r)) u
  | [], _ => parityOver_zero r
  | _ :: _, [] => parityOver_zero r
  | _ :: ds, false :: us => parity_shift r ds us
  | d :: ds, true :: us => by
    change parityOver r (fun i => xor (d i) (spanShift ds us i)) =
      xor (parityOver r d) (dotB (ds.map (parityOver r)) us)
    rw [parityOver_xor, parity_shift]

#print axioms parity_shift

private def rowMask (Y : List Nat) (r : Row) : List Bool :=
  (Y.map unitDir).map (parityOver r)

private theorem rowMask_length (Y : List Nat) (R : Rows) :
    ∀ a ∈ R.map (rowMask Y), a.length = Y.length := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  simp [rowMask]

#print axioms rowMask_length

private theorem Detect.ann0 (h : Detect Y R) (hy : Y.Nodup) :
    Ann0_145 Y.length (R.map (rowMask Y)) := by
  intro u hu hort
  have hz : ∀ i, spanShift (Y.map unitDir) u i = false := by
    apply h _ (supported_shift Y u)
    intro r hr
    rw [parity_shift]
    exact hort _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact spanShift_pivots37 Y unitDir hy (fun _ _ _ _ => rfl) u
    (mem_allMasks_iff145.mp hu) (fun i _ => hz i)

#print axioms Detect.ann0

theorem Detect.length_le (h : Detect Y R) (hy : Y.Nodup) : Y.length ≤ R.length := by
  simpa only [List.length_map] using
    length_ge_of_ann0_145 Y.length _ (rowMask_length Y R) (h.ann0 hy)

#print axioms Detect.length_le

private theorem nodup_of_min_length (R : Rows)
    (h : ∀ I : Rows, (∀ r ∈ R, r ∈ I) → R.length ≤ I.length) : R.Nodup := by
  induction R with
  | nil => exact List.nodup_nil
  | cons r R ih =>
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hr
      have hle := h R (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hr
        · exact ht)
      exact Nat.lt_irrefl R.length hle
    · apply ih
      intro I hi
      have hle := h (r :: I) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hi _ ht))
      simpa using hle

#print axioms nodup_of_min_length

theorem Square.rows (h : Square Y R) : R.Nodup := by
  apply nodup_of_min_length
  intro I hi
  rw [h.size]
  exact (h.det.extend hi).length_le h.cols

#print axioms Square.rows

theorem Square.solve (h : Square Y R) (b : Row → Bool) :
    ∃ z : Bits, Supported Y z ∧ ∀ r ∈ R, parityOver r z = b r := by
  have hp := phi_perm145 Y.length _ (rowMask_length Y R) (h.det.ann0 h.cols)
    (by rw [List.length_map, h.size])
  have hb : R.map b ∈ allMasks Y.length := mem_allMasks_iff145.mpr (by rw [List.length_map, h.size])
  obtain ⟨u, _, he⟩ := List.mem_map.mp (hp.mem_iff.mpr hb)
  refine ⟨spanShift (Y.map unitDir) u, supported_shift Y u, ?_⟩
  intro r hr
  rw [List.map_map] at he
  rw [parity_shift]
  exact List.map_eq_map_iff.mp he r hr

#print axioms Square.solve

end KnuthMatrix

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows}

/-- Sum the impulse solutions for the rows of A with odd parity on z.
At each coordinate the sum reads the parity of the rows selected there. -/
theorem sum_impulses (u : Row → Bits)
    (hu : ∀ r, Supported Y (u r) ∧ ∀ s ∈ R, parityOver s (u r) = decide (s = r))
    (z : Bits) {A : Rows} (ha : A.Nodup) :
    ∃ t : Bits, Supported Y t ∧
      (∀ s ∈ R, parityOver s t = if s ∈ A then parityOver s z else false) ∧
      (∀ q ∈ Y, parityOver (A.filter (fun r => u r q)).flatten z = t q) := by
  induction A with
  | nil =>
    refine ⟨fun _ => false, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
    intro s _
    simp [parityOver_zero]
  | cons r A ih =>
    obtain ⟨hr, hA⟩ := List.nodup_cons.mp ha
    obtain ⟨t, ht, he, hv⟩ := ih hA
    let d := if parityOver r z then u r else (fun _ => false)
    have hd : Supported Y d := by
      unfold d
      split
      · exact (hu r).1
      · exact fun _ _ => rfl
    have hdots (s : Row) (hs : s ∈ R) :
        parityOver s d = if s = r then parityOver r z else false := by
      cases hb : parityOver r z <;> simp [d, hb, (hu r).2 s hs, parityOver_zero]
    refine ⟨xorDir d t, hd.xor ht, ?_, ?_⟩
    · intro s hs
      unfold xorDir
      rw [parityOver_xor, hdots s hs, he s hs]
      by_cases hsr : s = r
      · subst s
        simp [hr]
      · simp [hsr]
    · intro q hq
      cases hbit : u r q <;> cases hb : parityOver r z <;>
        simp [hbit, par_append, hb, hv q hq, xorDir, d]

#print axioms sum_impulses

theorem Square.inverse_rows (h : Square Y R) {q : Nat} (hq : q ∈ Y) :
    ∃ I J : Rows, R.Perm (I ++ J) ∧ Isolates Y I q := by
  let u (r : Row) := Classical.choose (h.solve (fun s => decide (s = r)))
  have hu (r : Row) : Supported Y (u r) ∧ ∀ s ∈ R, parityOver s (u r) = decide (s = r) :=
    Classical.choose_spec (h.solve (fun s => decide (s = r)))
  refine ⟨_, _, (List.filter_append_perm (fun r => u r q) R).symm, ?_⟩
  intro z hz
  obtain ⟨t, ht, he, hv⟩ := sum_impulses u hu z h.rows
  have heq : t = z := h.det.eq (fun i hi => (ht i hi).trans (hz i hi).symm)
    (fun s hr => (he s hr).trans (ite_eq_left hr))
  exact (hv q hq).trans (congrFun heq q)

#print axioms Square.inverse_rows

theorem Square.no_zero_sum (h : Square Y R) {I J : Rows} (hp : R.Perm (I ++ J))
    (hz : ∀ z : Bits, Supported Y z → parityOver I.flatten z = false) : I = [] := by
  cases I with
  | nil => rfl
  | cons r I =>
    have hp' : R.Perm (r :: (I ++ J)) := hp
    have hn := (List.nodup_cons.mp (hp'.nodup_iff.mp h.rows)).1
    obtain ⟨z, hsz, he⟩ := h.solve (fun s => decide (s = r))
    have hr := he r (hp'.mem_iff.mpr List.mem_cons_self)
    have ht : parityOver I.flatten z = false := by
      apply par_rows_zero
      intro s hm
      have hin : s ∈ I ++ J := List.mem_append_left _ hm
      have hne : s ≠ r := fun eq => hn (eq ▸ hin)
      rw [he s (hp'.mem_iff.mpr (List.mem_cons_of_mem _ hin)), decide_eq_false hne]
    have hbad := hz z hsz
    rw [List.flatten_cons, par_append, hr, ht] at hbad
    simp at hbad

#print axioms Square.no_zero_sum

end KnuthMatrix

namespace KnuthMatrix

variable {Y : List Nat} {R I J : Rows} {q : Nat} {r : Row}

/-- In a test on the smaller set of columns the erased coordinate is zero.
    It suffices to recover the erased row equation under that assumption. -/
private theorem Square.pivot_test (h : Square Y (r :: R)) (hq : q ∈ Y)
    (test : ∀ w : Bits, Supported Y w → w q = false →
      (∀ s ∈ R, parityOver s w = false) → parityOver r w = false) :
    Square (Y.erase q) R := by
  refine ⟨h.cols.erase q, ?_, ?_⟩
  · rw [List.length_erase_of_mem hq, ← h.size, List.length_cons]
    omega
  · intro w hw he
    have hw' : Supported Y w := hw.mono (fun _ hi => List.mem_of_mem_erase hi)
    apply h.det w hw'
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact test w hw' (hw q h.cols.not_mem_erase) he
    exact he s hs

#print axioms Square.pivot_test

/-- A solution of the remaining equations with a one at q certifies this pivot. -/
theorem Square.pivot (h : Square Y (r :: R)) (hq : q ∈ Y) {z : Bits}
    (hz : Supported Y z) (hu : ∀ s ∈ R, parityOver s z = false) (ho : z q = true) :
    Square (Y.erase q) R := by
  apply h.pivot_test hq
  intro w hw hwq he
  have hrz : parityOver r z = true := by
    cases e : parityOver r z with
    | true => rfl
    | false =>
      have h0 := h.det z hz (by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact e
        exact hu s hs) q
      rw [ho] at h0
      contradiction
  cases e : parityOver r w with
  | false => rfl
  | true =>
    have eq : w = z := by
      apply h.det.eq (fun i hi => (hw i hi).trans (hz i hi).symm)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact e.trans hrz.symm
      exact (he s hs).trans (hu s hs).symm
    rw [eq, ho] at hwq
    contradiction

#print axioms Square.pivot

/-- If the sum of a block of rows isolates q, any row of the block
    can be the pivot row. Here the chosen row has been moved to the front. -/
theorem Isolates.pivot (hI : Isolates Y (r :: I) q)
    (h : Square Y (r :: I ++ J)) (hq : q ∈ Y) : Square (Y.erase q) (I ++ J) := by
  apply h.pivot_test hq
  intro w hw hwq he
  have h0 : parityOver I.flatten w = false :=
    par_rows_zero (fun s hs => he s (List.mem_append_left _ hs))
  have eq := hI w hw
  rw [List.flatten_cons, par_append, h0, Bool.xor_false, hwq] at eq
  exact eq

#print axioms Isolates.pivot

theorem Square.pivot_erase (h : Square Y R) (hq : q ∈ Y) (hp : R.Perm (I ++ J))
    (hI : Isolates Y I q) (hr : r ∈ I) : Square (Y.erase q) (R.erase r) := by
  have pe := List.perm_cons_erase hr
  have hp' : R.Perm (r :: (I.erase r ++ J)) := hp.trans (pe.append_right J)
  have hrR : r ∈ R := hp.mem_iff.mpr (List.mem_append_left J hr)
  have hI' : Isolates Y (r :: I.erase r) q := by
    intro z hz
    rw [← par_rows_perm pe, hI z hz]
  exact (hI'.pivot (h.perm hp') hq).perm
    (hp'.symm.trans (List.perm_cons_erase hrR)).cons_inv

#print axioms Square.pivot_erase

theorem par_erase_of_zero {z : Bits} (h : z q = false) (a : Row) :
    parityOver (a.erase q) z = parityOver a z := by
  by_cases hq : q ∈ a
  · rw [par_perm (List.perm_cons_erase hq) z]
    change parityOver (a.erase q) z = xor (z q) (parityOver (a.erase q) z)
    rw [h, Bool.false_xor]
  rw [List.erase_of_not_mem hq]

#print axioms par_erase_of_zero

theorem Square.erase_col (h : Square Y R) {p : Nat} (hp : p ∉ Y) :
    Square Y (R.map (fun a => a.erase p)) := by
  refine ⟨h.cols, by rw [List.length_map, h.size], ?_⟩
  intro z hz he
  apply h.det z hz
  intro a ha
  rw [← par_erase_of_zero (hz p hp) a]
  exact he _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

#print axioms Square.erase_col

end KnuthMatrix
