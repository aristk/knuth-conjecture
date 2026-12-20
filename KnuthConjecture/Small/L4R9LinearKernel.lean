import KnuthConjecture.Foundations.GateEliminationClassify

set_option autoImplicit false
namespace L4R9LinearKernel

/-- A Boolean vector whose dimension is tracked by the type. -/
inductive BVec : Nat → Type
  | nil : BVec 0
  | cons {n : Nat} : Bool → BVec n → BVec (n + 1)

namespace BVec

def zero : {n : Nat} → BVec n
  | 0 => .nil
  | n + 1 => .cons false (zero (n := n))

def bxor : {n : Nat} → BVec n → BVec n → BVec n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (xor a b) (bxor u v)

def dot : {n : Nat} → BVec n → BVec n → Bool
  | 0, .nil, .nil => false
  | _ + 1, .cons a u, .cons b v => xor (a && b) (dot u v)

@[simp] theorem dot_zero_left
    {n : Nat} (v : BVec n) :
    dot zero v = false := by
  induction v with
  | nil => rfl
  | cons b v ih =>
      simp [zero, dot, ih]

@[simp] theorem dot_zero_right
    {n : Nat} (v : BVec n) :
    dot v zero = false := by
  induction v with
  | nil => rfl
  | cons b v ih =>
      cases b <;> simp [zero, dot, ih]

 theorem xor_eq_false_iff_eq (a b : Bool) :
    xor a b = false ↔ a = b := by
  cases a <;> cases b <;> simp [xor]

 theorem and_xor_left (a b c : Bool) :
    ((xor a b) && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

 theorem dot_bxor_left
    {n : Nat} (u v d : BVec n) :
    dot (bxor u v) d = xor (dot u d) (dot v d) := by
  induction n with
  | zero =>
      cases u <;> cases v <;> cases d <;> rfl
  | succ n ih =>
      cases u with
      | cons a u =>
        cases v with
        | cons b v =>
          cases d with
          | cons e d =>
            simp only [bxor, dot, and_xor_left, ih]
            cases a <;> cases b <;> cases e <;>
              cases hU : dot u d <;> cases hV : dot v d <;> rfl

 theorem cons_tail_ne_zero
    {n : Nat} {b : Bool} {v : BVec n}
    (hv : v ≠ zero) :
    BVec.cons b v ≠ zero := by
  intro h
  cases n with
  | zero =>
      cases v
      exact hv rfl
  | succ n =>
      cases v with
      | cons c w =>
        cases h
        exact hv rfl

/-- Delete the pivot coordinate after XOR-eliminating a row's head. -/
def eliminateTail
    {n : Nat} (pivotTail : BVec n) : BVec (n + 1) → BVec n
  | .cons false tail => tail
  | .cons true tail => bxor tail pivotTail

/--
If not all rows have zero first coordinate, expose the first pivot row.
The decomposition is purely structural and performs no finite search tactic.
-/
theorem exists_pivot_decomposition
    {n : Nat} (rows : List (BVec (n + 1)))
    (h : ¬ ∀ r ∈ rows,
      match r with | .cons b _ => b = false) :
    ∃ pre post : List (BVec (n + 1)), ∃ tail : BVec n,
      rows = pre ++ (.cons true tail) :: post := by
  induction rows with
  | nil =>
      exfalso
      apply h
      intro r hr
      simp at hr
  | cons r rows ih =>
      cases r with
      | cons b tail =>
        cases b with
        | false =>
          by_cases hrest : ∀ r ∈ rows,
              match r with | .cons b _ => b = false
          · exfalso
            apply h
            intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hr
            · rfl
            · exact hrest r hr
          · obtain ⟨pre, post, p, hp⟩ := ih hrest
            exact ⟨(.cons false tail) :: pre, post, p, by simp [hp]⟩
        | true =>
          exact ⟨[], rows, tail, rfl⟩

private theorem dot_cons_of_eliminateTail_eq_false
    {n : Nat} (pivotTail tailDir : BVec n) (r : BVec (n + 1))
    (hz : dot (eliminateTail pivotTail r) tailDir = false) :
    dot r (BVec.cons (dot pivotTail tailDir) tailDir) = false := by
  cases r with
  | cons b tail =>
    cases b with
    | false =>
      simpa [dot, eliminateTail] using hz
    | true =>
      have heq : dot tail tailDir = dot pivotTail tailDir :=
        (xor_eq_false_iff_eq _ _).1
          (by simpa [eliminateTail, dot_bxor_left] using hz)
      simp [dot, heq]

/--
Homogeneous Gaussian elimination over F2: fewer equations than coordinates
always have a nonzero common kernel vector.

No enumeration is used.  A pivot in the first column removes one equation and
one coordinate; if no pivot exists, that coordinate is free.
-/
theorem exists_nonzero_kernel :
    ∀ n : Nat, ∀ rows : List (BVec n),
      rows.length < n →
      ∃ d : BVec n,
        d ≠ zero ∧
        ∀ r ∈ rows, dot r d = false := by
  intro n
  induction n with
  | zero =>
      intro rows hlen
      omega
  | succ n ih =>
      intro rows hlen
      by_cases hall : ∀ r ∈ rows,
          match r with | .cons b _ => b = false
      · let d : BVec (n + 1) := .cons true zero
        refine ⟨d, ?_, ?_⟩
        · intro hd
          unfold d at hd
          cases n with
          | zero =>
              simp [zero] at hd
          | succ n =>
              simp [zero] at hd
        · intro r hr
          have hh := hall r hr
          cases r with
          | cons b tail =>
            cases b with
            | false =>
              simp [d, dot]
            | true =>
              simp at hh
      · obtain ⟨pre, post, pivotTail, hrows⟩ :=
          exists_pivot_decomposition rows hall
        let rest : List (BVec (n + 1)) := pre ++ post
        let reduced : List (BVec n) :=
          rest.map (eliminateTail pivotTail)
        have hrestLen : rest.length + 1 = rows.length := by
          rw [hrows]
          simp [rest]
          omega
        have hredLen : reduced.length < n := by
          simp [reduced]
          omega
        obtain ⟨tailDir, htailNZ, htail⟩ := ih reduced hredLen
        let headDir : Bool := dot pivotTail tailDir
        let d : BVec (n + 1) := .cons headDir tailDir
        refine ⟨d, cons_tail_ne_zero htailNZ, ?_⟩
        intro r hr
        rw [hrows] at hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hpre | hrestMem
        · have rr : r ∈ rest := by
            simp [rest, hpre]
          have hredMem : eliminateTail pivotTail r ∈ reduced := by
            unfold reduced
            exact List.mem_map.mpr ⟨r, rr, rfl⟩
          exact dot_cons_of_eliminateTail_eq_false pivotTail tailDir r (htail _ hredMem)
        · rcases hrestMem with rfl | hpost
          · simp [d, headDir, dot]
          · have rr : r ∈ rest := by
              simp [rest, hpost]
            have hredMem : eliminateTail pivotTail r ∈ reduced := by
              unfold reduced
              exact List.mem_map.mpr ⟨r, rr, rfl⟩
            exact dot_cons_of_eliminateTail_eq_false pivotTail tailDir r (htail _ hredMem)

end BVec
end L4R9LinearKernel
