import KnuthConjecture.Charts.V3n7Bridge

set_option autoImplicit false

/-!
# Homogeneous test for a reversible XOR network

Names are natural numbers. A row is the list of positions of an
equation. Its phase is immaterial here. Only auxiliary names are
unknowns, so in the test for a kernel vector all other coordinates
must be zero. No topological ordering of the rows is required.
-/

namespace KnuthMatrix

abbrev Bits := Nat → Bool
abbrev Row := List Nat
abbrev Rows := List Row

def Supported (Y : List Nat) (z : Bits) : Prop :=
  ∀ i, i ∉ Y → z i = false

def Detect (Y : List Nat) (R : Rows) : Prop :=
  ∀ z : Bits, Supported Y z → (∀ r ∈ R, parityOver r z = false) → ∀ i, z i = false

structure Square (Y : List Nat) (R : Rows) : Prop where
  cols : Y.Nodup
  size : R.length = Y.length
  det : Detect Y R

/-- Adding the rows of I isolates q among the unknowns Y. -/
def Isolates (Y : List Nat) (I : Rows) (q : Nat) : Prop :=
  ∀ z : Bits, Supported Y z → parityOver I.flatten z = z q

variable {Y Z : List Nat} {R I J : Rows} {q : Nat} {z : Bits}

theorem Supported.mono (h : Supported Y z) (hs : ∀ i ∈ Y, i ∈ Z) : Supported Z z :=
  fun i hi => h i (fun hh => hi (hs i hh))

#print axioms Supported.mono

theorem Supported.xor {t : Bits} (hz : Supported Y z) (ht : Supported Y t) :
    Supported Y (xorDir z t) := by
  intro i hi
  simp [xorDir, hz i hi, ht i hi]

#print axioms Supported.xor

theorem support_unit (hq : q ∈ Y) : Supported Y (unitDir q) := by
  intro i hi
  have hn : i ≠ q := fun e => hi (e.symm ▸ hq)
  simp [unitDir, hn]

#print axioms support_unit

theorem par_congr {x y : Bits} {r : Row} (h : ∀ i ∈ r, x i = y i) :
    parityOver r x = parityOver r y := by
  unfold parityOver
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.foldr_cons, List.foldr_cons, h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

#print axioms par_congr

theorem par_zero {r : Row} (h : ∀ i ∈ r, z i = false) : parityOver r z = false :=
  (par_congr (y := fun _ => false) h).trans (parityOver_zero r)

#print axioms par_zero

theorem par_append (a b : Row) (x : Bits) :
    parityOver (a ++ b) x = xor (parityOver a x) (parityOver b x) := by
  induction a with
  | nil => exact (Bool.false_xor _).symm
  | cons i a ih =>
    change xor (x i) (parityOver (a ++ b) x) = xor (xor (x i) (parityOver a x)) _
    rw [ih, Bool.xor_assoc]

#print axioms par_append

theorem par_perm {a b : Row} (h : a.Perm b) (x : Bits) : parityOver a x = parityOver b x := by
  rw [parityOver_filter145, parityOver_filter145, (h.filter x).length_eq]

#print axioms par_perm

theorem par_rows_zero (he : ∀ r ∈ R, parityOver r z = false) :
    parityOver R.flatten z = false := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [List.flatten_cons, par_append, he r List.mem_cons_self, Bool.false_xor]
    exact ih fun t ht => he t (List.mem_cons_of_mem _ ht)

#print axioms par_rows_zero

theorem par_rows_perm (e : R.Perm I) (x : Bits) :
    parityOver R.flatten x = parityOver I.flatten x :=
  par_perm e.flatten x

#print axioms par_rows_perm

theorem Detect.eq (h : Detect Y R) {x y : Bits} (hxy : ∀ i, i ∉ Y → x i = y i)
    (he : ∀ r ∈ R, parityOver r x = parityOver r y) : x = y := by
  have h0 := h (xorDir x y) (by intro i hi; simp [xorDir, hxy i hi])
    (by intro r hr; unfold xorDir; rw [parityOver_xor, he r hr, Bool.xor_self])
  exact funext fun i => bxor_false145 (h0 i)

#print axioms Detect.eq

theorem Detect.subset (h : Detect Y R) (hs : ∀ i ∈ Z, i ∈ Y) : Detect Z R :=
  fun x hx => h x (hx.mono hs)

#print axioms Detect.subset

theorem Detect.extend (h : Detect Y R) (hs : ∀ r ∈ R, r ∈ I) : Detect Y I :=
  fun x hx he => h x hx (fun r hr => he r (hs r hr))

#print axioms Detect.extend

theorem Square.perm (h : Square Y R) (e : R.Perm I) : Square Y I :=
  ⟨h.cols, e.length_eq.symm.trans h.size, h.det.extend (fun _ => e.mem_iff.mp)⟩

#print axioms Square.perm

theorem Square.permCols (h : Square Y R) (e : Y.Perm Z) : Square Z R :=
  ⟨e.nodup_iff.mp h.cols, h.size.trans e.length_eq, h.det.subset (fun _ => e.mem_iff.mpr)⟩

#print axioms Square.permCols

theorem Square.nil : Square [] [] := by
  exact ⟨.nil, rfl, fun _ hs _ i => hs i (by simp)⟩

#print axioms Square.nil

end KnuthMatrix
