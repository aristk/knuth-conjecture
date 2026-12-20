import KnuthConjecture.Network.Square

set_option autoImplicit false

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows} {q p : Nat}

theorem par_map (r : Row) (f : Nat → Nat) (z : Bits) :
    parityOver (r.map f) z = parityOver r (fun i => z (f i)) := by
  induction r with
  | nil => rfl
  | cons i r ih => exact congrArg (xor (z (f i))) ih

#print axioms par_map

theorem par_filter (r : Row) (f : Nat → Bool) (z : Bits) :
    parityOver (r.filter f) z = parityOver r (fun i => if f i then z i else false) := by
  unfold parityOver
  induction r with
  | nil => rfl
  | cons i r ih => cases hi : f i <;> simp [hi, ih]

#print axioms par_filter

/-- Restore the erased coordinate to satisfy the first equation.
    Substitution in the remaining equations then preserves detection. -/
private theorem Square.substitute {r : Row} (h : Square Y (r :: R)) (hq : q ∈ Y)
    (F : Row → Row) (lift : Bits → Bits)
    (keep : ∀ z i, i ≠ q → lift z i = z i)
    (first : ∀ z, parityOver r (lift z) = false)
    (rest : ∀ s z, parityOver (F s) z = parityOver s (lift z)) :
    Square (Y.erase q) (R.map F) := by
  refine ⟨h.cols.erase q, ?_, ?_⟩
  · rw [List.length_map, List.length_erase_of_mem hq, ← h.size, List.length_cons]
    omega
  intro z hz he i
  by_cases hi : i = q
  · exact hz i (hi.symm ▸ h.cols.not_mem_erase)
  have hs : Supported Y (lift z) := by
    intro j hj
    have hn : j ≠ q := fun e => hj (e.symm ▸ hq)
    rw [keep z j hn]
    exact hz j (fun hm => hj (List.mem_of_mem_erase hm))
  rw [← keep z i hi]
  apply h.det _ hs _ i
  intro s hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact first z
  rw [← rest s z]
  exact he _ (List.mem_map.mpr ⟨s, hm, rfl⟩)

#print axioms Square.substitute

theorem Square.short_one (h : Square Y ([q] :: R)) (hq : q ∈ Y) :
    Square (Y.erase q) (R.map (fun r => r.filter (fun i => i != q))) := by
  refine h.substitute hq _ (fun z i => if i != q then z i else false) ?_ ?_ ?_
  · intro z i hi
    simp [hi]
  · intro z
    simp [parityOver]
  · exact fun s z => par_filter s _ z

#print axioms Square.short_one

theorem Square.short_two (h : Square Y ([q,p] :: R)) (hq : q ∈ Y) (hp : q ≠ p) :
    Square (Y.erase q) (R.map (fun r => r.map (fun i => if i = q then p else i))) := by
  refine h.substitute hq _ (fun z i => z (if i = q then p else i)) ?_ ?_ ?_
  · intro z i hi
    simp [hi]
  · intro z
    simp [parityOver, Ne.symm hp]
  · exact fun s z => par_map s _ z

#print axioms Square.short_two

end KnuthMatrix

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows} {a b : Row} {q : Nat}

/-- Two occurrences of q in different rows can be eliminated together.
Extend a kernel vector of the new system by solving the first row for q. -/
theorem Square.glue (h : Square Y ((q :: a) :: (q :: b) :: R)) (hq : q ∈ Y)
    (ha : q ∉ a) (hb : q ∉ b) (hr : q ∉ R.flatten) :
    Square (Y.erase q) ((a ++ b) :: R) := by
  refine ⟨h.cols.erase q, ?_, ?_⟩
  · rw [List.length_erase_of_mem hq, ← h.size]
    rfl
  intro z hz he
  let x := upd z q (parityOver a z)
  have hxq : x q = parityOver a z := by simp [x, upd]
  have hx {i : Nat} (hi : i ≠ q) : x i = z i := by simp [x, upd, hi]
  have hy : Supported Y x := by
    intro i hi
    rw [hx (i := i) (fun e => hi (e.symm ▸ hq))]
    exact hz i (fun hm => hi (List.mem_of_mem_erase hm))
  have hp (s : Row) (hs : q ∉ s) : parityOver s x = parityOver s z :=
    par_congr (fun i hm => hx (i := i) (fun e => hs (e ▸ hm)))
  have hzero : ∀ i, x i = false := by
    apply h.det x hy
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · change xor (x q) (parityOver a x) = false
      rw [hxq, hp a ha, Bool.xor_self]
    rcases List.mem_cons.mp hs with rfl | hs
    · change xor (x q) (parityOver b x) = false
      rw [hxq, hp b hb, ← par_append]
      exact he _ List.mem_cons_self
    · rw [hp s (fun hqs => hr (List.mem_flatten.mpr ⟨s, hs, hqs⟩))]
      exact he _ (List.mem_cons_of_mem _ hs)
  intro i
  by_cases hi : i = q
  · subst i
    exact hz q h.cols.not_mem_erase
  · exact (hx hi).symm.trans (hzero i)

#print axioms Square.glue

/-- A column private to the first row gives a unit pivot. -/
theorem Square.drop_private (h : Square Y (a :: R)) (hq : q ∈ Y) (hr : q ∉ R.flatten) :
    Square (Y.erase q) R := by
  apply h.pivot hq (support_unit hq) _ (unitDir_self q)
  exact fun s hs => parityOver_unitDir_not_mem s q
    (fun hqs => hr (List.mem_flatten.mpr ⟨s, hs, hqs⟩))

#print axioms Square.drop_private

/-- Replacing a row by the same linear form preserves the kernel test. -/
theorem Square.replace_row (h : Square Y (a :: R))
    (he : ∀ z : Bits, parityOver a z = parityOver b z) : Square Y (b :: R) := by
  refine ⟨h.cols, h.size, ?_⟩
  intro z hz hh
  apply h.det z hz
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact (he z).trans (hh _ List.mem_cons_self)
  · exact hh _ (List.mem_cons_of_mem _ hs)

#print axioms Square.replace_row

theorem Square.cancel (h : Square Y ((q :: q :: a) :: R)) : Square Y (a :: R) := by
  apply h.replace_row
  intro z
  change xor (z q) (xor (z q) (parityOver a z)) = parityOver a z
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

#print axioms Square.cancel

theorem Square.perm_row (h : Square Y (a :: R)) (hp : a.Perm b) : Square Y (b :: R) :=
  h.replace_row (par_perm hp)

#print axioms Square.perm_row

end KnuthMatrix

namespace KnuthMatrix

variable {Y : List Nat} {R : Rows} {a b : Row} {q p u : Nat}

/-- Add a fresh unknown and an equation determining it. -/
theorem Square.prepend (h : Square Y R) (hq : q ∉ Y) (ha : q ∉ a) (hr : q ∉ R.flatten) :
    Square (q :: Y) ((q :: a) :: R) := by
  refine ⟨List.nodup_cons.mpr ⟨hq, h.cols⟩, by simp only [List.length_cons, h.size], ?_⟩
  intro z hz he
  let w : Bits := fun i => if i = q then false else z i
  have hw : Supported Y w := by
    intro i hi
    by_cases hiq : i = q
    · simp [w, hiq]
    simp [w, hiq, hz i (by simp [hiq, hi])]
  have hw0 : ∀ i, w i = false := by
    apply h.det w hw
    intro s hs
    refine (par_congr ?_).trans (he s (List.mem_cons_of_mem _ hs))
    intro i hi
    have hiq : i ≠ q := fun e => hr (List.mem_flatten.mpr ⟨s, hs, e ▸ hi⟩)
    simp [w, hiq]
  have h0 (i : Nat) (hi : i ≠ q) : z i = false := by
    simpa [w, hi] using hw0 i
  intro i
  by_cases hi : i = q
  · subst i
    have eq : xor (z q) (parityOver a z) = false := he _ List.mem_cons_self
    have ha0 : parityOver a z = false := par_zero (fun j hj => h0 j (fun e => ha (e ▸ hj)))
    exact (bxor_false145 eq).trans ha0
  exact h0 i hi

#print axioms Square.prepend

/-- Replacing the second row is harmless if the first and new second equations
    together imply the old second equation. -/
private theorem Square.replace_second (h : Square Y (a :: b :: R)) {c : Row}
    (he : ∀ z : Bits, parityOver a z = false → parityOver c z = false → parityOver b z = false) :
    Square Y (a :: c :: R) := by
  refine ⟨h.cols, h.size, ?_⟩
  intro z hz hz0
  apply h.det z hz
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hz0 _ List.mem_cons_self
  rcases List.mem_cons.mp hs with rfl | hs
  · exact he z (hz0 _ List.mem_cons_self) (hz0 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact hz0 s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))

#print axioms Square.replace_second

theorem Square.add_head (h : Square Y (a :: b :: R)) :
    Square Y (a :: (a ++ b) :: R) := by
  apply h.replace_second
  intro z ha hab
  rwa [par_append, ha, Bool.false_xor] at hab

#print axioms Square.add_head

/-- Use the first equation q = p + u in the next row. -/
private theorem Square.fold_pair (h : Square Y ([q, p, u] :: (p :: u :: a) :: R)) :
    Square Y ([q, p, u] :: (q :: a) :: R) := by
  apply h.replace_second
  intro z hq ha
  change xor (z q) (xor (z p) (xor (z u) false)) = false at hq
  rw [Bool.xor_false] at hq
  change xor (z p) (xor (z u) (parityOver a z)) = false
  rw [← Bool.xor_assoc, ← bxor_false145 hq]
  exact ha

#print axioms Square.fold_pair

theorem Square.split_row (h : Square Y ((p :: u :: a) :: R)) (hq : q ∉ Y)
    (hr : q ∉ ((p :: u :: a) :: R).flatten) :
    Square (q :: Y) ([q, p, u] :: (q :: a) :: R) := by
  have hpu : q ∉ [p, u] := by
    simp only [List.flatten_cons, List.cons_append, List.mem_cons, not_or] at hr
    simp [hr.1, hr.2.1]
  exact (h.prepend hq hpu hr).fold_pair

#print axioms Square.split_row

theorem Square.factor (h : Square Y ((p :: u :: a) :: (p :: u :: b) :: R)) (hq : q ∉ Y)
    (hr : q ∉ ((p :: u :: a) :: (p :: u :: b) :: R).flatten) :
    Square (q :: Y) ([q, p, u] :: (q :: a) :: (q :: b) :: R) := by
  have h' := h.split_row hq hr
  have h'' : Square (q :: Y) ([q, p, u] :: (p :: u :: b) :: (q :: a) :: R) :=
    h'.perm ((List.Perm.swap _ _ _).cons _)
  exact h''.fold_pair.perm ((List.Perm.swap _ _ _).cons _)

#print axioms Square.factor

end KnuthMatrix
