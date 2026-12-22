import KnuthConjecture.Network.PairTree

set_option autoImplicit false

/-! # Two single-use pairs on five bits of odd parity

For the weight-one test suppose the first private pair detects 00.
Against a third bit the new input has three distinguishable rows.
A disjoint private pair would have to detect 00 as well. With both
pairs contracted the remaining three-input problem has three rows
on every pair, even though its domain omits one point.
-/

namespace KnuthNet.Restriction.Odd

def last := product true quad
def left := pair (corner true true) last W
def right := pair (corner true true) A B
def one := five 4 true false

theorem mixed : Rows one left A [B,C] := by
  intro q h
  have x : q false false ≠ q false true :=
    distinct_at h (true,false,false,false) (true,true,false,false)
      (by simp [B,C,Y,Z]) (Ne.symm Bool.false_ne_true)
  have y : q false false ≠ q true false :=
    distinct_at h (true,false,false,true) (false,false,false,true)
      (by simp [B,C,Y,Z]) Bool.false_ne_true
  have z : q false true ≠ q true false :=
    distinct_at h (true,true,false,true) (false,false,false,true)
      (by simp [B,C,Y,Z]) Bool.false_ne_true
  exact three_ne x y z

-- At the two pair indicators 00, 01 and 11 compare the last bit.
-- The rows are 0, the negated bit, and 1 on the available point.
theorem pair_rows : Rows one right left [C] := by
  intro q h
  have x : q false false ≠ q true false :=
    distinct_at h (true,true,true,false) (true,false,false,false)
      (by simp [C,Z]) Bool.false_ne_true
  have y : q false false ≠ q true true :=
    distinct_at h (true,true,true,true) (false,false,false,true)
      (by simp [C,Z]) Bool.false_ne_true
  have z : q true false ≠ q true true :=
    distinct_at h (true,false,false,true) (false,false,false,true)
      (by simp [C,Z]) Bool.false_ne_true
  exact three_ne x y z

theorem right_rows : Rows one right C [left] := by
  intro q h
  have x : q false false ≠ q false true :=
    distinct_at h (false,true,false,false) (false,true,true,true)
      (by simp; rfl) (Ne.symm Bool.false_ne_true)
  have y : q false false ≠ q true false :=
    distinct_at h (true,true,true,false) (true,false,false,false)
      (by simp; rfl) Bool.false_ne_true
  have z : q false true ≠ q true false :=
    distinct_at h (true,true,true,true) (true,false,false,false)
      (by simp; rfl) Bool.false_ne_true
  exact three_ne x y z

theorem left_rows : Rows one left C [right] := by
  intro q h
  have x : q false false ≠ q false true :=
    distinct_at h (true,false,false,false) (true,false,false,true)
      (by simp; rfl) (Ne.symm Bool.false_ne_true)
  have y : q false false ≠ q true false :=
    distinct_at h (true,true,true,false) (false,true,false,false)
      (by simp; rfl) Bool.false_ne_true
  have z : q false true ≠ q true false :=
    distinct_at h (true,true,true,true) (false,true,false,false)
      (by simp; rfl) Bool.false_ne_true
  exact three_ne x y z

theorem both : Lower one [right,left,C] 3 := by
  apply by_rows (L := [right,left,C]) (by decide)
  intro x y R hp
  exact perm_three hp (Rows one) pair_rows pair_rows.swap right_rows right_rows.swap
    left_rows left_rows.swap

theorem disjoint_pair : Join one A B [left,C] 3 := by
  intro q h det
  have ne : q false false ≠ q true true :=
    distinct_at det (true,false,false,false) (true,true,true,false)
      (by simp [C,Z];rfl) (Ne.symm Bool.false_ne_true)
  rcases h.diagonal ne with rfl | rfl
  · have ne' : corner false false false false ≠ corner false false false true :=
      distinct_at det (true,false,false,false) (true,false,true,false)
        (by simp [C,Z];rfl) (Ne.symm Bool.false_ne_true)
    exact (ne' rfl).elim
  exact both

theorem one_after_pair : Lower one [left,A,B,C] 4 := by
  have sym : Exchangeable one [last,W,A,B,C] := five_symm _ _
  have sub (T) (hp : [A,B,C].Perm T) := sym.after_pair (corner true true) hp
  have ess := essential_control sub mixed
  exact by_tree (ess.changes (by decide)) (by decide) ess.missing
    (join_control sub mixed.join disjoint_pair)

#print axioms one_after_pair

end KnuthNet.Restriction.Odd
