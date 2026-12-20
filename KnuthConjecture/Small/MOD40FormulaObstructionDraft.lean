import KnuthConjecture.Small.L4FormulaUnrollBridge

set_option autoImplicit false
namespace L4FormulaUnrollBridge.BFormula
variable {ι : Type}

def leafSize : BFormula ι → Nat
  | .var _ => 1
  | .xorLike _ l r => leafSize l + leafSize r
  | .andLike _ _ _ l r => leafSize l + leafSize r

theorem leafSize_pos (F : BFormula ι) : 0 < F.leafSize := by
  induction F with
  | var i => simp [leafSize]
  | xorLike a l r ihL ihR =>
      simp [leafSize]
      omega
  | andLike a b g l r ihL ihR =>
      simp [leafSize]
      omega

theorem leafSize_eq_one_iff {F : BFormula ι} :
    F.leafSize = 1 ↔ ∃ i, F = .var i := by
  constructor
  · intro h
    cases F with
    | var i => exact ⟨i, rfl⟩
    | xorLike a l r =>
        have hl := leafSize_pos l
        have hr := leafSize_pos r
        simp [leafSize] at h
        omega
    | andLike a b g l r =>
        have hl := leafSize_pos l
        have hr := leafSize_pos r
        simp [leafSize] at h
        omega
  · rintro ⟨i, rfl⟩
    simp [leafSize]

theorem leafSize_le_two_shape {F : BFormula ι}
    (h : F.leafSize ≤ 2) :
    (∃ i, F = .var i) ∨
    (∃ a i j, F = .xorLike a (.var i) (.var j)) ∨
    (∃ a b g i j, F = .andLike a b g (.var i) (.var j)) := by
  cases F with
  | var i => exact Or.inl ⟨i, rfl⟩
  | xorLike a l r =>
      have hlp := leafSize_pos l
      have hrp := leafSize_pos r
      have hle : l.leafSize + r.leafSize ≤ 2 := by
        simpa [leafSize] using h
      have hl1 : l.leafSize = 1 := by omega
      have hr1 : r.leafSize = 1 := by omega
      rcases leafSize_eq_one_iff.mp hl1 with ⟨i, rfl⟩
      rcases leafSize_eq_one_iff.mp hr1 with ⟨j, rfl⟩
      exact Or.inr (Or.inl ⟨a, i, j, rfl⟩)
  | andLike a b g l r =>
      have hlp := leafSize_pos l
      have hrp := leafSize_pos r
      have hle : l.leafSize + r.leafSize ≤ 2 := by
        simpa [leafSize] using h
      have hl1 : l.leafSize = 1 := by omega
      have hr1 : r.leafSize = 1 := by omega
      rcases leafSize_eq_one_iff.mp hl1 with ⟨i, rfl⟩
      rcases leafSize_eq_one_iff.mp hr1 with ⟨j, rfl⟩
      exact Or.inr (Or.inr ⟨a, b, g, i, j, rfl⟩)

end L4FormulaUnrollBridge.BFormula
namespace MOD40FormulaObstructionDraft
open L4FormulaUnrollBridge

def setVar {ι : Type} [DecidableEq ι]
    (x : ι → Bool) (i : ι) (b : Bool) : ι → Bool :=
  fun j => if j = i then b else x j

def bderiv {ι : Type} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) : Bool :=
  xor (f (setVar x i false)) (f (setVar x i true))

theorem BFormula.eval_setVar_eq_of_leafCount_zero
    {ι : Type} [DecidableEq ι]
    (F : BFormula ι) (i : ι)
    (hzero : BFormula.leafCount F i = 0)
    (x : ι → Bool) (b : Bool) :
    BFormula.eval F (setVar x i b) = BFormula.eval F x := by
  induction F with
  | var j =>
      by_cases hji : j = i
      · subst j
        simp [BFormula.leafCount] at hzero
      · simp [BFormula.eval, setVar, hji]
  | xorLike a l r ihL ihR =>
      have hl : BFormula.leafCount l i = 0 := by
        simp [BFormula.leafCount] at hzero
        omega
      have hr : BFormula.leafCount r i = 0 := by
        simp [BFormula.leafCount] at hzero
        omega
      simp [BFormula.eval, ihL hl, ihR hr]
  | andLike a bb g l r ihL ihR =>
      have hl : BFormula.leafCount l i = 0 := by
        simp [BFormula.leafCount] at hzero
        omega
      have hr : BFormula.leafCount r i = 0 := by
        simp [BFormula.leafCount] at hzero
        omega
      simp [BFormula.eval, ihL hl, ihR hr]

theorem xor_gate_deriv
    (u0 u1 v a : Bool) :
    xor (evalGate (.xorLike a) u0 v)
        (evalGate (.xorLike a) u1 v) =
      xor u0 u1 := by
  cases u0 <;> cases u1 <;> cases v <;> cases a <;> rfl

theorem xor_gate_deriv_right
    (u v0 v1 a : Bool) :
    xor (evalGate (.xorLike a) u v0)
        (evalGate (.xorLike a) u v1) =
      xor v0 v1 := by
  cases u <;> cases v0 <;> cases v1 <;> cases a <;> rfl

theorem and_gate_deriv_left
    (u0 u1 v a b g : Bool) :
    xor (evalGate (.andLike a b g) u0 v)
        (evalGate (.andLike a b g) u1 v) =
      ((xor u0 u1) && (xor v b)) := by
  cases u0 <;> cases u1 <;> cases v <;>
    cases a <;> cases b <;> cases g <;> rfl

theorem and_gate_deriv_right
    (u v0 v1 a b g : Bool) :
    xor (evalGate (.andLike a b g) u v0)
        (evalGate (.andLike a b g) u v1) =
      ((xor v0 v1) && (xor u a)) := by
  cases u <;> cases v0 <;> cases v1 <;>
    cases a <;> cases b <;> cases g <;> rfl

theorem and_gate_pass_left
    (u v a b g : Bool)
    (h : xor v b = true) :
    evalGate (.andLike a b g) u v = xor u (xor a g) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases g <;>
    simp_all [evalGate]

theorem and_gate_pass_right
    (u v a b g : Bool)
    (h : xor u a = true) :
    evalGate (.andLike a b g) u v = xor v (xor b g) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases g <;>
    simp_all [evalGate]

theorem nat_mem_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have hh := ih h
        simp
        omega

structure PolSibling (ι : Type) where
  formula : BFormula ι
  polarity : Bool

structure PathSummary (ι : Type) where
  andSibs : List (PolSibling ι)
  xorSibs : List (BFormula ι)
  bias : Bool

namespace PathSummary
variable {ι : Type}

def empty : PathSummary ι := ⟨[], [], false⟩

def addXor (P : PathSummary ι) (a : Bool) (G : BFormula ι) :
    PathSummary ι :=
  { andSibs := P.andSibs
    xorSibs := G :: P.xorSibs
    bias := xor P.bias a }

def addAnd (P : PathSummary ι) (G : BFormula ι)
    (pol passBias : Bool) : PathSummary ι :=
  { andSibs := ⟨G, pol⟩ :: P.andSibs
    xorSibs := P.xorSibs
    bias := xor P.bias passBias }

def factorValue (S : PolSibling ι) (x : ι → Bool) : Bool :=
  xor (BFormula.eval S.formula x) S.polarity

def andValue (P : PathSummary ι) (x : ι → Bool) : Bool :=
  P.andSibs.foldr (fun S acc => factorValue S x && acc) true

def xorTerms (P : PathSummary ι) (x : ι → Bool) : Bool :=
  P.xorSibs.foldr (fun G acc => xor (BFormula.eval G x) acc) false

def xorValue (P : PathSummary ι) (x : ι → Bool) : Bool :=
  xor (P.xorTerms x) P.bias

def andSize (P : PathSummary ι) : Nat :=
  (P.andSibs.map (fun S => BFormula.leafSize S.formula)).sum

def xorSize (P : PathSummary ι) : Nat :=
  (P.xorSibs.map BFormula.leafSize).sum

def siblingSize (P : PathSummary ι) : Nat := P.andSize + P.xorSize

theorem xorValue_addXor
    (P : PathSummary ι) (a : Bool) (G : BFormula ι)
    (x : ι → Bool) :
    (P.addXor a G).xorValue x =
      xor (xor (P.xorValue x) (BFormula.eval G x)) a := by
  unfold addXor xorValue xorTerms
  simp
  generalize hT :
    P.xorSibs.foldr
      (fun H acc => xor (BFormula.eval H x) acc) false = t
  cases t <;> cases P.bias <;> cases BFormula.eval G x <;> cases a <;> rfl

theorem xorValue_addAnd
    (P : PathSummary ι) (G : BFormula ι)
    (pol passBias : Bool) (x : ι → Bool) :
    (P.addAnd G pol passBias).xorValue x =
      xor (P.xorValue x) passBias := by
  change xor (P.xorTerms x) (xor P.bias passBias) =
    xor (xor (P.xorTerms x) P.bias) passBias
  cases P.xorTerms x <;> cases P.bias <;> cases passBias <;> rfl

end PathSummary

inductive UniquePath {ι : Type} [DecidableEq ι]
    (i : ι) : BFormula ι → PathSummary ι → Prop
  | var : UniquePath i (.var i) PathSummary.empty
  | xorL
      (a : Bool) {L R : BFormula ι} {P : PathSummary ι}
      (hR : BFormula.leafCount R i = 0)
      (hP : UniquePath i L P) :
      UniquePath i (.xorLike a L R) (P.addXor a R)
  | xorR
      (a : Bool) {L R : BFormula ι} {P : PathSummary ι}
      (hL : BFormula.leafCount L i = 0)
      (hP : UniquePath i R P) :
      UniquePath i (.xorLike a L R) (P.addXor a L)
  | andL
      (a b g : Bool) {L R : BFormula ι} {P : PathSummary ι}
      (hR : BFormula.leafCount R i = 0)
      (hP : UniquePath i L P) :
      UniquePath i (.andLike a b g L R)
        (P.addAnd R b (xor a g))
  | andR
      (a b g : Bool) {L R : BFormula ι} {P : PathSummary ι}
      (hL : BFormula.leafCount L i = 0)
      (hP : UniquePath i R P) :
      UniquePath i (.andLike a b g L R)
        (P.addAnd L a (xor b g))

namespace UniquePath

theorem exists_of_leafCount_one
    {ι : Type} [DecidableEq ι]
    (F : BFormula ι) (i : ι)
    (hone : BFormula.leafCount F i = 1) :
    ∃ P : PathSummary ι, UniquePath i F P := by
  induction F with
  | var j =>
      by_cases hji : j = i
      · subst j
        exact ⟨PathSummary.empty, UniquePath.var⟩
      · simp [BFormula.leafCount, hji] at hone
  | xorLike a L R ihL ihR =>
      have hsum : BFormula.leafCount L i + BFormula.leafCount R i = 1 := by
        simpa [BFormula.leafCount] using hone
      rcases (show
          (BFormula.leafCount L i = 1 ∧ BFormula.leafCount R i = 0) ∨
          (BFormula.leafCount L i = 0 ∧ BFormula.leafCount R i = 1) by omega) with
        h | h
      · rcases ihL h.1 with ⟨P, hP⟩
        exact ⟨P.addXor a R, UniquePath.xorL a h.2 hP⟩
      · rcases ihR h.2 with ⟨P, hP⟩
        exact ⟨P.addXor a L, UniquePath.xorR a h.1 hP⟩
  | andLike a b g L R ihL ihR =>
      have hsum : BFormula.leafCount L i + BFormula.leafCount R i = 1 := by
        simpa [BFormula.leafCount] using hone
      rcases (show
          (BFormula.leafCount L i = 1 ∧ BFormula.leafCount R i = 0) ∨
          (BFormula.leafCount L i = 0 ∧ BFormula.leafCount R i = 1) by omega) with
        h | h
      · rcases ihL h.1 with ⟨P, hP⟩
        exact ⟨P.addAnd R b (xor a g), UniquePath.andL a b g h.2 hP⟩
      · rcases ihR h.2 with ⟨P, hP⟩
        exact ⟨P.addAnd L a (xor b g), UniquePath.andR a b g h.1 hP⟩

theorem leafSize_eq_one_add_siblingSize
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P) :
    F.leafSize = 1 + P.siblingSize := by
  induction h with
  | var => simp [BFormula.leafSize, PathSummary.empty, PathSummary.siblingSize,
      PathSummary.andSize, PathSummary.xorSize]
  | xorL a hR hP ih =>
      simp [BFormula.leafSize, PathSummary.siblingSize,
        PathSummary.andSize, PathSummary.xorSize,
        PathSummary.addXor] at ih ⊢
      omega
  | xorR a hL hP ih =>
      simp [BFormula.leafSize, PathSummary.siblingSize,
        PathSummary.andSize, PathSummary.xorSize,
        PathSummary.addXor] at ih ⊢
      omega
  | andL a b g hR hP ih =>
      simp [BFormula.leafSize, PathSummary.siblingSize,
        PathSummary.andSize, PathSummary.xorSize,
        PathSummary.addAnd] at ih ⊢
      omega
  | andR a b g hL hP ih =>
      simp [BFormula.leafSize, PathSummary.siblingSize,
        PathSummary.andSize, PathSummary.xorSize,
        PathSummary.addAnd] at ih ⊢
      omega

theorem leafCount_partition
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P) (j : ι) :
    BFormula.leafCount F j =
      (if j = i then 1 else 0) +
      (P.andSibs.map (fun S => BFormula.leafCount S.formula j)).sum +
      (P.xorSibs.map (fun G => BFormula.leafCount G j)).sum := by
  induction h with
  | var =>
      by_cases hji : j = i
      · subst j
        simp [BFormula.leafCount, PathSummary.empty]
      · have hij : i ≠ j := Ne.symm hji
        simp [BFormula.leafCount, PathSummary.empty, hji, hij]
  | xorL a hR hP ih =>
      simp [BFormula.leafCount, PathSummary.addXor,
        ih, Nat.add_assoc]
      omega
  | xorR a hL hP ih =>
      simp [BFormula.leafCount, PathSummary.addXor,
        ih, Nat.add_assoc]
      omega
  | andL a b g hR hP ih =>
      simp [BFormula.leafCount, PathSummary.addAnd,
        ih, Nat.add_assoc]
      omega
  | andR a b g hL hP ih =>
      simp [BFormula.leafCount, PathSummary.addAnd,
        ih, Nat.add_assoc]
      omega

theorem leafCount_path_var
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P) :
    BFormula.leafCount F i = 1 := by
  induction h with
  | var => simp [BFormula.leafCount]
  | xorL a hR hP ih => simp [BFormula.leafCount, hR, ih]
  | xorR a hL hP ih => simp [BFormula.leafCount, hL, ih]
  | andL a b g hR hP ih => simp [BFormula.leafCount, hR, ih]
  | andR a b g hL hP ih => simp [BFormula.leafCount, hL, ih]

theorem andSibling_avoids_path_var
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P)
    {S : PolSibling ι} (hS : S ∈ P.andSibs) :
    BFormula.leafCount S.formula i = 0 := by
  have hp := leafCount_partition h i
  have hone := leafCount_path_var h
  simp at hp
  have hmem :
      BFormula.leafCount S.formula i ∈
        P.andSibs.map (fun T => BFormula.leafCount T.formula i) := by
    exact List.mem_map.mpr ⟨S, hS, rfl⟩
  have hle :
      BFormula.leafCount S.formula i ≤
        (P.andSibs.map (fun T => BFormula.leafCount T.formula i)).sum :=
    nat_mem_le_sum hmem
  omega

theorem xorSibling_avoids_path_var
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P)
    {G : BFormula ι} (hG : G ∈ P.xorSibs) :
    BFormula.leafCount G i = 0 := by
  have hp := leafCount_partition h i
  have hone := leafCount_path_var h
  simp at hp
  have hmem :
      BFormula.leafCount G i ∈
        P.xorSibs.map (fun H => BFormula.leafCount H i) := by
    exact List.mem_map.mpr ⟨G, hG, rfl⟩
  have hle :
      BFormula.leafCount G i ≤
        (P.xorSibs.map (fun H => BFormula.leafCount H i)).sum :=
    nat_mem_le_sum hmem
  omega

theorem deriv_eq_andValue
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P) :
    ∀ x : ι → Bool,
      bderiv (BFormula.eval F) i x = P.andValue x := by
  induction h with
  | var =>
      intro x
      simp [bderiv, setVar, BFormula.eval,
        PathSummary.empty, PathSummary.andValue]
  | xorL a hR hP ih =>
      intro x
      have hR0 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hR x false
      have hR1 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hR x true
      unfold bderiv
      simp only [BFormula.eval]
      rw [hR0, hR1, xor_gate_deriv]
      simpa [bderiv, PathSummary.addXor, PathSummary.andValue] using ih x
  | xorR a hL hP ih =>
      intro x
      have hL0 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hL x false
      have hL1 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hL x true
      unfold bderiv
      simp only [BFormula.eval]
      rw [hL0, hL1, xor_gate_deriv_right]
      simpa [bderiv, PathSummary.addXor, PathSummary.andValue] using ih x
  | andL a b g hR hP ih =>
      intro x
      have hR0 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hR x false
      have hR1 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hR x true
      unfold bderiv
      simp only [BFormula.eval]
      rw [hR0, hR1, and_gate_deriv_left]
      have ih' := ih x
      unfold bderiv at ih'
      rw [ih']
      simp [PathSummary.addAnd, PathSummary.andValue,
        PathSummary.factorValue, Bool.and_comm]
  | andR a b g hL hP ih =>
      intro x
      have hL0 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hL x false
      have hL1 := BFormula.eval_setVar_eq_of_leafCount_zero
        _ _ hL x true
      unfold bderiv
      simp only [BFormula.eval]
      rw [hL0, hL1]
      rw [and_gate_deriv_right]
      have ih' := ih x
      unfold bderiv at ih'
      rw [ih']
      simp [PathSummary.addAnd, PathSummary.andValue,
        PathSummary.factorValue, Bool.and_comm]

theorem andValue_true_of_mem
    {ι : Type} (P : PathSummary ι)
    {S : PolSibling ι} (hS : S ∈ P.andSibs)
    {x : ι → Bool} (h : P.andValue x = true) :
    PathSummary.factorValue S x = true := by
  unfold PathSummary.andValue at h
  have aux (xs : List (PolSibling ι))
      (hmem : S ∈ xs)
      (hfold : xs.foldr
        (fun U acc => PathSummary.factorValue U x && acc) true = true) :
      PathSummary.factorValue S x = true := by
    induction xs with
    | nil => simp at hmem
    | cons T ts ih =>
        simp only [List.foldr_cons] at hfold
        have hboth : PathSummary.factorValue T x = true ∧
            ts.foldr (fun U acc => PathSummary.factorValue U x && acc) true = true := by
          cases ht : PathSummary.factorValue T x <;>
            cases hs : ts.foldr
              (fun U acc => PathSummary.factorValue U x && acc) true <;>
            simp [ht, hs] at hfold ⊢
        rcases List.mem_cons.mp hmem with hST | hmem
        · subst S
          exact hboth.1
        · exact ih hmem hboth.2
  exact aux P.andSibs hS h

theorem zero_cofactor_eq_xorValue_of_deriv_one
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (h : UniquePath i F P) :
    ∀ x : ι → Bool,
      bderiv (BFormula.eval F) i x = true →
      BFormula.eval F (setVar x i false) = P.xorValue x := by
  induction h with
  | var =>
      intro x hd
      simp [BFormula.eval, setVar,
        PathSummary.empty, PathSummary.xorValue,
        PathSummary.xorTerms]
  | @xorL a L R P hR hP ih =>
      intro x hd
      have hR0 := BFormula.eval_setVar_eq_of_leafCount_zero
        R i hR x false
      have hR1 := BFormula.eval_setVar_eq_of_leafCount_zero
        R i hR x true
      have hdL : bderiv (BFormula.eval L) i x = true := by
        unfold bderiv at hd ⊢
        simp only [BFormula.eval] at hd
        rw [hR0, hR1, xor_gate_deriv] at hd
        exact hd
      have hih := ih x hdL
      simp only [BFormula.eval]
      rw [hR0, hih, PathSummary.xorValue_addXor]
      rfl
  | @xorR a L R P hL hP ih =>
      intro x hd
      have hL0 := BFormula.eval_setVar_eq_of_leafCount_zero
        L i hL x false
      have hL1 := BFormula.eval_setVar_eq_of_leafCount_zero
        L i hL x true
      have hdR : bderiv (BFormula.eval R) i x = true := by
        unfold bderiv at hd ⊢
        simp only [BFormula.eval] at hd
        rw [hL0, hL1, xor_gate_deriv_right] at hd
        exact hd
      have hih := ih x hdR
      simp only [BFormula.eval]
      rw [hL0, hih, PathSummary.xorValue_addXor]
      cases BFormula.eval L x <;> cases P.xorValue x <;> cases a <;> rfl
  | @andL a b g L R P hR hP ih =>
      intro x hd
      have hR0 := BFormula.eval_setVar_eq_of_leafCount_zero
        R i hR x false
      have hR1 := BFormula.eval_setVar_eq_of_leafCount_zero
        R i hR x true
      have hdChildAnd :
          (bderiv (BFormula.eval L) i x &&
              xor (BFormula.eval R x) b) = true := by
        unfold bderiv at hd
        simp only [BFormula.eval] at hd
        rw [hR0, hR1, and_gate_deriv_left] at hd
        exact hd
      have hdChild : bderiv (BFormula.eval L) i x = true := by
        cases h1 : bderiv (BFormula.eval L) i x <;>
          simp_all
      have hfactor : xor (BFormula.eval R x) b = true := by
        cases h1 : xor (BFormula.eval R x) b <;>
          simp_all
      have hih := ih x hdChild
      simp only [BFormula.eval]
      rw [hR0, hih, and_gate_pass_left _ _ _ _ _ hfactor,
        PathSummary.xorValue_addAnd]
  | @andR a b g L R P hL hP ih =>
      intro x hd
      have hL0 := BFormula.eval_setVar_eq_of_leafCount_zero
        L i hL x false
      have hL1 := BFormula.eval_setVar_eq_of_leafCount_zero
        L i hL x true
      have hdChildAnd :
          (bderiv (BFormula.eval R) i x &&
              xor (BFormula.eval L x) a) = true := by
        unfold bderiv at hd
        simp only [BFormula.eval] at hd
        rw [hL0, hL1, and_gate_deriv_right] at hd
        exact hd
      have hdChild : bderiv (BFormula.eval R) i x = true := by
        cases h1 : bderiv (BFormula.eval R) i x <;>
          simp_all
      have hfactor : xor (BFormula.eval L x) a = true := by
        cases h1 : xor (BFormula.eval L x) a <;>
          simp_all
      have hih := ih x hdChild
      simp only [BFormula.eval]
      rw [hL0, hih, and_gate_pass_right _ _ _ _ _ hfactor,
        PathSummary.xorValue_addAnd]

end UniquePath

theorem fin4_cases (i : Fin 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
    omega
  rcases h with h | h | h | h
  · left; apply Fin.ext; simpa using h
  · right; left; apply Fin.ext; simpa using h
  · right; right; left; apply Fin.ext; simpa using h
  · right; right; right; apply Fin.ext; change i.val = 3; exact h

def o1 (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0

def o2 (i : Fin 4) : Fin 4 :=
  if i = 0 then 2 else if i = 1 then 2 else 1

def o3 (i : Fin 4) : Fin 4 := if i = 3 then 2 else 3

theorem others_spec (i : Fin 4) :
    o1 i ≠ i ∧ o2 i ≠ i ∧ o3 i ≠ i ∧
    o1 i ≠ o2 i ∧ o1 i ≠ o3 i ∧ o2 i ≠ o3 i ∧
    (∀ j : Fin 4, j ≠ i → j = o1 i ∨ j = o2 i ∨ j = o3 i) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [o1, o2, o3] <;>
    intro j hj <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all

def Dbool (a b c : Bool) : Bool :=
  xor true (xor a (xor b (xor c (a && b && c))))

def Dmodel (i : Fin 4) (x : Fin 4 → Bool) : Bool :=
  Dbool (x (o1 i)) (x (o2 i)) (x (o3 i))

def M40 (x : Fin 4 → Bool) : Bool := MOD 3 0 4 (lift4 x)

theorem M40_deriv_eq_Dmodel (i : Fin 4) (x : Fin 4 → Bool) :
    bderiv M40 i x = Dmodel i x := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    cases h0 : x 0 <;> cases h1 : x 1 <;>
    cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [bderiv, M40, Dmodel, Dbool, setVar,
      o1, o2, o3, lift4, MOD, popcountBelow,
      List.countP, List.countP.go, List.range, List.range.loop,
      h0, h1, h2, h3]

def mkOthers (i : Fin 4) (a b c : Bool) : Fin 4 → Bool :=
  fun j =>
    if j = o1 i then a
    else if j = o2 i then b
    else if j = o3 i then c
    else false

theorem mkOthers_o1 (i : Fin 4) (a b c : Bool) :
    mkOthers i a b c (o1 i) = a := by
  simp [mkOthers]

theorem mkOthers_o2 (i : Fin 4) (a b c : Bool) :
    mkOthers i a b c (o2 i) = b := by
  have hs := others_spec i
  simp [mkOthers, hs.2.2.2.1.symm]

theorem mkOthers_o3 (i : Fin 4) (a b c : Bool) :
    mkOthers i a b c (o3 i) = c := by
  have hs := others_spec i
  simp [mkOthers, hs.2.2.2.2.1.symm, hs.2.2.2.2.2.1.symm]

theorem Dmodel_mkOthers (i : Fin 4) (a b c : Bool) :
    Dmodel i (mkOthers i a b c) = Dbool a b c := by
  simp [Dmodel, mkOthers_o1, mkOthers_o2, mkOthers_o3]

theorem D_support_complete_two
    (i j k : Fin 4)
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (bj bk : Bool) :
    ∃ x : Fin 4 → Bool,
      Dmodel i x = true ∧ x j = bj ∧ x k = bk := by
  have hs := others_spec i
  rcases hs.2.2.2.2.2.2 j hji with hj1 | hj2 | hj3 <;>
  rcases hs.2.2.2.2.2.2 k hki with hk1 | hk2 | hk3
  · subst j; subst k; exact False.elim (hjk rfl)
  · subst j; subst k
    refine ⟨mkOthers i bj bk (xor bj bk), ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o1 _ _ _ _
    · exact mkOthers_o2 _ _ _ _
  · subst j; subst k
    refine ⟨mkOthers i bj (xor bj bk) bk, ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o1 _ _ _ _
    · exact mkOthers_o3 _ _ _ _
  · subst j; subst k
    refine ⟨mkOthers i bk bj (xor bj bk), ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o2 _ _ _ _
    · exact mkOthers_o1 _ _ _ _
  · subst j; subst k; exact False.elim (hjk rfl)
  · subst j; subst k
    refine ⟨mkOthers i (xor bj bk) bj bk, ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o2 _ _ _ _
    · exact mkOthers_o3 _ _ _ _
  · subst j; subst k
    refine ⟨mkOthers i bk (xor bj bk) bj, ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o3 _ _ _ _
    · exact mkOthers_o1 _ _ _ _
  · subst j; subst k
    refine ⟨mkOthers i (xor bj bk) bk bj, ?_, ?_, ?_⟩
    · simp [Dmodel_mkOthers, Dbool]
      cases bj <;> cases bk <;> decide
    · exact mkOthers_o3 _ _ _ _
    · exact mkOthers_o2 _ _ _ _
  · subst j; subst k; exact False.elim (hjk rfl)

theorem D_support_complete_one
    (i j : Fin 4) (hji : j ≠ i) (bj : Bool) :
    ∃ x : Fin 4 → Bool, Dmodel i x = true ∧ x j = bj := by
  have hs := others_spec i
  rcases hs.2.2.2.2.2.2 j hji with hj1 | hj2 | hj3
  · subst j
    refine ⟨mkOthers i bj false bj, ?_, mkOthers_o1 _ _ _ _⟩
    simp [Dmodel_mkOthers, Dbool]
  · subst j
    refine ⟨mkOthers i false bj bj, ?_, mkOthers_o2 _ _ _ _⟩
    simp [Dmodel_mkOthers, Dbool]
  · subst j
    refine ⟨mkOthers i false bj bj, ?_, mkOthers_o3 _ _ _ _⟩
    simp [Dmodel_mkOthers, Dbool]

def Nonconstant {α : Type} (f : α → Bool) : Prop :=
  ∃ x y, f x ≠ f y

theorem Dmodel_nonconstant (i : Fin 4) : Nonconstant (Dmodel i) := by
  refine ⟨mkOthers i false false false,
    mkOthers i true false false, ?_⟩
  simp [Dmodel_mkOthers, Dbool]

theorem factor_constant_true_of_small_on_D_support
    (i : Fin 4) (S : PolSibling (Fin 4))
    (havoid : BFormula.leafCount S.formula i = 0)
    (hsize : S.formula.leafSize ≤ 2)
    (htrue : ∀ x, Dmodel i x = true → PathSummary.factorValue S x = true) :
    ∀ x, PathSummary.factorValue S x = true := by
  rcases S with ⟨F, pol⟩
  intro x
  rcases BFormula.leafSize_le_two_shape hsize with
    ⟨j, hjF⟩ | ⟨a, j, k, hjkF⟩ | ⟨a, b, g, j, k, hjkF⟩
  · change F = BFormula.var j at hjF
    subst F
    have hji : j ≠ i := by
      intro h
      subst j
      simp [BFormula.leafCount] at havoid
    rcases D_support_complete_one i j hji (x j) with ⟨y, hyD, hyj⟩
    have hy := htrue y hyD
    simpa [PathSummary.factorValue, BFormula.eval, hyj] using hy
  · change F = BFormula.xorLike a (.var j) (.var k) at hjkF
    subst F
    have hji : j ≠ i := by
      intro h; subst j
      simp [BFormula.leafCount] at havoid
    have hki : k ≠ i := by
      intro h; subst k
      simp [BFormula.leafCount] at havoid
    by_cases hjk : j = k
    · subst k
      rcases D_support_complete_one i j hji (x j) with ⟨y, hyD, hyj⟩
      have hy := htrue y hyD
      simpa [PathSummary.factorValue, BFormula.eval, hyj] using hy
    · rcases D_support_complete_two i j k hji hki hjk (x j) (x k) with
        ⟨y, hyD, hyj, hyk⟩
      have hy := htrue y hyD
      simpa [PathSummary.factorValue, BFormula.eval, hyj, hyk] using hy
  · change F = BFormula.andLike a b g (.var j) (.var k) at hjkF
    subst F
    have hji : j ≠ i := by
      intro h; subst j
      simp [BFormula.leafCount] at havoid
    have hki : k ≠ i := by
      intro h; subst k
      simp [BFormula.leafCount] at havoid
    by_cases hjk : j = k
    · subst k
      rcases D_support_complete_one i j hji (x j) with ⟨y, hyD, hyj⟩
      have hy := htrue y hyD
      simpa [PathSummary.factorValue, BFormula.eval, hyj] using hy
    · rcases D_support_complete_two i j k hji hki hjk (x j) (x k) with
        ⟨y, hyD, hyj, hyk⟩
      have hy := htrue y hyD
      simpa [PathSummary.factorValue, BFormula.eval, hyj, hyk] using hy

attribute [local instance] Classical.propDecidable

noncomputable def ncCount {ι : Type} : List (PolSibling ι) → Nat
  | [] => 0
  | S :: ss =>
      (if Nonconstant (PathSummary.factorValue S) then 1 else 0) + ncCount ss

theorem not_nonconstant_constant
    {α : Type} [Inhabited α] (f : α → Bool)
    (h : ¬ Nonconstant f) :
    ∃ b, ∀ x, f x = b := by
  let x0 : α := default
  refine ⟨f x0, ?_⟩
  intro x
  by_cases hne : f x = f x0
  · exact hne
  · exact False.elim (h ⟨x, x0, hne⟩)

theorem andValue_constant_of_ncCount_zero
    {ι : Type} [Inhabited (ι → Bool)]
    (ss : List (PolSibling ι))
    (hzero : ncCount ss = 0) :
    ∃ b, ∀ x, ss.foldr
      (fun S acc => PathSummary.factorValue S x && acc) true = b := by
  induction ss with
  | nil => exact ⟨true, by intro x; rfl⟩
  | cons S ss ih =>
      by_cases hnc : Nonconstant (PathSummary.factorValue S)
      · simp [ncCount, hnc] at hzero
      · have hzTail : ncCount ss = 0 := by
          simp [ncCount, hnc] at hzero
          exact hzero
        rcases not_nonconstant_constant _ hnc with ⟨bS, hbS⟩
        rcases ih hzTail with ⟨bT, hbT⟩
        exact ⟨bS && bT, by intro x; simp [hbS x, hbT x]⟩

theorem ncCount_pos_of_andValue_nonconstant
    {ι : Type} [Inhabited (ι → Bool)]
    (P : PathSummary ι)
    (hnc : Nonconstant P.andValue) :
    0 < ncCount P.andSibs := by
  by_cases hz : ncCount P.andSibs = 0
  · rcases andValue_constant_of_ncCount_zero P.andSibs hz with ⟨b, hb⟩
    rcases hnc with ⟨x, y, hxy⟩
    exact False.elim (hxy (by simp [PathSummary.andValue, hb x, hb y]))
  · omega

theorem andSize_ge_mul_ncCount
    {ι : Type} (P : PathSummary ι) (m : Nat)
    (hmin : ∀ S ∈ P.andSibs,
      Nonconstant (PathSummary.factorValue S) →
      m ≤ S.formula.leafSize) :
    m * ncCount P.andSibs ≤ P.andSize := by
  unfold PathSummary.andSize
  suffices h : ∀ L : List (PolSibling ι),
      (∀ S ∈ L, Nonconstant (PathSummary.factorValue S) → m ≤ S.formula.leafSize) →
      m * ncCount L ≤ (List.map (fun S => S.formula.leafSize) L).sum from
    h P.andSibs hmin
  intro L
  induction L with
  | nil => intro _; simp [ncCount]
  | cons S ss ih =>
      intro hmin
      by_cases hnc : Nonconstant (PathSummary.factorValue S)
      · have hS := hmin S (by simp) hnc
        have htail :
            ∀ T ∈ ss,
              Nonconstant (PathSummary.factorValue T) →
              m ≤ T.formula.leafSize := by
          intro T hT
          exact hmin T (by simp [hT])
        have hi := ih htail
        simp [ncCount, hnc]
        have hexp : m * (1 + ncCount ss) = m + m * ncCount ss := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      · have htail :
            ∀ T ∈ ss,
              Nonconstant (PathSummary.factorValue T) →
              m ≤ T.formula.leafSize := by
          intro T hT
          exact hmin T (by simp [hT])
        have hi := ih htail
        simp [ncCount, hnc]
        omega

theorem unique_nonconstant_factor_of_ncCount_one
    {ι : Type} [Inhabited (ι → Bool)]
    (ss : List (PolSibling ι))
    (hone : ncCount ss = 1)
    (hncProd : Nonconstant
      (fun x => ss.foldr
        (fun S acc => PathSummary.factorValue S x && acc) true)) :
    ∃ S, S ∈ ss ∧
      Nonconstant (PathSummary.factorValue S) ∧
      ∀ x,
        ss.foldr
          (fun T acc => PathSummary.factorValue T x && acc) true =
        PathSummary.factorValue S x := by
  induction ss with
  | nil => simp [ncCount] at hone
  | cons S ss ih =>
      by_cases hS : Nonconstant (PathSummary.factorValue S)
      · have hz : ncCount ss = 0 := by
          simp [ncCount, hS] at hone
          omega
        rcases andValue_constant_of_ncCount_zero ss hz with ⟨b, hb⟩
        have hbtrue : b = true := by
          cases b with
          | true => rfl
          | false =>
              exfalso
              rcases hncProd with ⟨x, y, hxy⟩
              apply hxy
              simp [hb x, hb y]
        refine ⟨S, by simp, hS, ?_⟩
        intro x
        simp [hb x, hbtrue]
      · have honeTail : ncCount ss = 1 := by
          simpa [ncCount, hS] using hone
        rcases not_nonconstant_constant _ hS with ⟨b, hb⟩
        have hbtrue : b = true := by
          cases b with
          | true => rfl
          | false =>
              exfalso
              rcases hncProd with ⟨x, y, hxy⟩
              apply hxy
              simp [hb x, hb y]
        have hncTail : Nonconstant
            (fun x => ss.foldr
              (fun T acc => PathSummary.factorValue T x && acc) true) := by
          rcases hncProd with ⟨x, y, hxy⟩
          refine ⟨x, y, ?_⟩
          intro heq
          apply hxy
          simp [hb x, hb y, hbtrue, heq]
        rcases ih honeTail hncTail with ⟨T, hT, hTnc, hEq⟩
        refine ⟨T, by simp [hT], hTnc, ?_⟩
        intro x
        simp [hb x, hbtrue, hEq x]

theorem leafSize_eq_four_counts (F : BFormula (Fin 4)) :
    F.leafSize =
      BFormula.leafCount F 0 +
      BFormula.leafCount F 1 +
      BFormula.leafCount F 2 +
      BFormula.leafCount F 3 := by
  induction F with
  | var j =>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [BFormula.leafSize, BFormula.leafCount]
  | xorLike a L R ihL ihR =>
      simp [BFormula.leafSize, BFormula.leafCount, ihL, ihR]
      omega
  | andLike a b g L R ihL ihR =>
      simp [BFormula.leafSize, BFormula.leafCount, ihL, ihR]
      omega

theorem leafSize_eq_seven_of_profile
    (F : BFormula (Fin 4)) (i : Fin 4)
    (hone : BFormula.leafCount F i = 1)
    (htwo : ∀ j : Fin 4, j ≠ i → BFormula.leafCount F j = 2) :
    F.leafSize = 7 := by
  rw [leafSize_eq_four_counts]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h1 := htwo 1 (by simp)
    have h2 := htwo 2 (by simp)
    have h3 := htwo 3 (by simp)
    omega
  · have h0 := htwo 0 (by simp)
    have h2 := htwo 2 (by simp)
    have h3 := htwo 3 (by simp)
    omega
  · have h0 := htwo 0 (by simp)
    have h1 := htwo 1 (by simp)
    have h3 := htwo 3 (by simp)
    omega
  · have h0 := htwo 0 (by simp)
    have h1 := htwo 1 (by simp)
    have h2 := htwo 2 (by simp)
    omega

theorem Dmodel_other_essential
    (i j : Fin 4) (hji : j ≠ i) :
    ∃ x,
      Dmodel i (setVar x j false) ≠
      Dmodel i (setVar x j true) := by
  have hs := others_spec i
  rcases hs.2.2.2.2.2.2 j hji with rfl | rfl | rfl
  · refine ⟨mkOthers i false false false, ?_⟩
    simp [Dmodel, Dbool, setVar, mkOthers_o2, mkOthers_o3,
      hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
  · refine ⟨mkOthers i false false false, ?_⟩
    simp [Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o3,
      hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
  · refine ⟨mkOthers i false false false, ?_⟩
    simp [Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o2,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1]

theorem list_formula_size_zero_eq_nil
    {ι : Type} (xs : List (BFormula ι))
    (hzero : (xs.map BFormula.leafSize).sum = 0) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons G gs =>
      have hp := BFormula.leafSize_pos G
      simp at hzero
      omega

theorem xorSibs_shape_of_xorSize_le_one
    {ι : Type} (P : PathSummary ι)
    (hle : P.xorSize ≤ 1) :
    P.xorSibs = [] ∨
      ∃ k : ι, P.xorSibs = [.var k] := by
  cases hxs : P.xorSibs with
  | nil => exact Or.inl rfl
  | cons G gs =>
      have hp := BFormula.leafSize_pos G
      have hsum :
          G.leafSize + (gs.map BFormula.leafSize).sum ≤ 1 := by
        simpa [PathSummary.xorSize, hxs] using hle
      have hG1 : G.leafSize = 1 := by omega
      have hgs0 : (gs.map BFormula.leafSize).sum = 0 := by omega
      have hgs : gs = [] := list_formula_size_zero_eq_nil gs hgs0
      rcases BFormula.leafSize_eq_one_iff.mp hG1 with ⟨k, hk⟩
      subst G
      subst gs
      exact Or.inr ⟨k, by simp⟩

theorem xorValue_simple_of_xorSize_le_one
    {ι : Type} [DecidableEq ι]
    {i : ι} {F : BFormula ι} {P : PathSummary ι}
    (hP : UniquePath i F P)
    (hle : P.xorSize ≤ 1) :
    (∃ b : Bool, ∀ x, P.xorValue x = b) ∨
    (∃ k : ι, k ≠ i ∧ ∃ b : Bool,
      ∀ x, P.xorValue x = xor (x k) b) := by
  rcases xorSibs_shape_of_xorSize_le_one P hle with hnil | ⟨k, hsingle⟩
  · refine Or.inl ⟨P.bias, ?_⟩
    intro x
    simp [PathSummary.xorValue, PathSummary.xorTerms, hnil]
  · have hkMem : (.var k : BFormula ι) ∈ P.xorSibs := by
      rw [hsingle]
      simp
    have hk0 := UniquePath.xorSibling_avoids_path_var hP hkMem
    have hki : k ≠ i := by
      intro h
      subst k
      simp [BFormula.leafCount] at hk0
    refine Or.inr ⟨k, hki, P.bias, ?_⟩
    intro x
    simp [PathSummary.xorValue, PathSummary.xorTerms,
      hsingle, BFormula.eval]

theorem sibling_avoids_of_parent_zero
    {ι : Type} [DecidableEq ι]
    {pathVar z : ι} {F : BFormula ι} {P : PathSummary ι}
    (hP : UniquePath pathVar F P)
    (hF0 : BFormula.leafCount F z = 0) :
    (∀ S ∈ P.andSibs, BFormula.leafCount S.formula z = 0) ∧
    (∀ G ∈ P.xorSibs, BFormula.leafCount G z = 0) := by
  have hp := UniquePath.leafCount_partition hP z
  have hand0 :
      (P.andSibs.map (fun S => BFormula.leafCount S.formula z)).sum = 0 := by
    by_cases hz : z = pathVar
    · subst z
      simp at hp
      omega
    · simp [hz] at hp
      omega
  have hxor0 :
      (P.xorSibs.map (fun G => BFormula.leafCount G z)).sum = 0 := by
    by_cases hz : z = pathVar
    · subst z
      simp at hp
      omega
    · simp [hz] at hp
      omega
  constructor
  · intro S hS
    have hm : BFormula.leafCount S.formula z ∈
        P.andSibs.map (fun T => BFormula.leafCount T.formula z) :=
      List.mem_map.mpr ⟨S, hS, rfl⟩
    have hle := nat_mem_le_sum hm
    omega
  · intro G hG
    have hm : BFormula.leafCount G z ∈
        P.xorSibs.map (fun H => BFormula.leafCount H z) :=
      List.mem_map.mpr ⟨G, hG, rfl⟩
    have hle := nat_mem_le_sum hm
    omega

theorem xorValue_simple_avoids_two
    {ι : Type} [DecidableEq ι]
    {pathVar z : ι} {F : BFormula ι} {P : PathSummary ι}
    (hP : UniquePath pathVar F P)
    (hF0 : BFormula.leafCount F z = 0)
    (hle : P.xorSize ≤ 1) :
    (∃ b : Bool, ∀ x, P.xorValue x = b) ∨
    (∃ k : ι, k ≠ pathVar ∧ k ≠ z ∧ ∃ b : Bool,
      ∀ x, P.xorValue x = xor (x k) b) := by
  rcases xorSibs_shape_of_xorSize_le_one P hle with hnil | ⟨k, hsingle⟩
  · exact Or.inl ⟨P.bias, by
      intro x
      simp [PathSummary.xorValue, PathSummary.xorTerms, hnil]⟩
  · have hkMem : (.var k : BFormula ι) ∈ P.xorSibs := by
      rw [hsingle]
      simp
    have hkPath0 := UniquePath.xorSibling_avoids_path_var hP hkMem
    have hkPath : k ≠ pathVar := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkPath0
    have hkz0 := (sibling_avoids_of_parent_zero hP hF0).2 _ hkMem
    have hkz : k ≠ z := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkz0
    exact Or.inr ⟨k, hkPath, hkz, P.bias, by
      intro x
      simp [PathSummary.xorValue, PathSummary.xorTerms,
        hsingle, BFormula.eval]⟩

/--
The exact three-variable lemma, expressed on `Fin 4` with one unused
coordinate `i`.  `pol` is an arbitrary output polarity.
-/
theorem D_leaf_lower
    (G : BFormula (Fin 4))
    (i : Fin 4) (pol : Bool)
    (havoid : BFormula.leafCount G i = 0)
    (hsem : ∀ x,
      xor (BFormula.eval G x) pol = Dmodel i x) :
    5 ≤ G.leafSize := by
  apply Classical.byContradiction
  intro hnot
  have hle4 : G.leafSize ≤ 4 := by omega

  have hpos : ∀ j : Fin 4, j ≠ i → 0 < BFormula.leafCount G j := by
    intro j hji
    apply Classical.byContradiction
    intro hznot
    have hz : BFormula.leafCount G j = 0 := by omega
    rcases Dmodel_other_essential i j hji with ⟨x, hx⟩
    apply hx
    have h0 := hsem (setVar x j false)
    have h1 := hsem (setVar x j true)
    rw [BFormula.eval_setVar_eq_of_leafCount_zero G j hz x false] at h0
    rw [BFormula.eval_setVar_eq_of_leafCount_zero G j hz x true] at h1
    cases BFormula.eval G x <;>
      cases Dmodel i (setVar x j false) <;>
      cases Dmodel i (setVar x j true) <;>
      cases pol <;> simp_all

  have hj : ∃ j : Fin 4, j ≠ i ∧ BFormula.leafCount G j = 1 := by
    rw [leafSize_eq_four_counts] at hle4
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · have p1 := hpos 1 (by simp)
      have p2 := hpos 2 (by simp)
      have p3 := hpos 3 (by simp)
      by_cases h1 : BFormula.leafCount G 1 = 1
      · exact ⟨1, by simp, h1⟩
      by_cases h2 : BFormula.leafCount G 2 = 1
      · exact ⟨2, by simp, h2⟩
      have h3 : BFormula.leafCount G 3 = 1 := by omega
      exact ⟨3, by simp, h3⟩
    · have p0 := hpos 0 (by simp)
      have p2 := hpos 2 (by simp)
      have p3 := hpos 3 (by simp)
      by_cases h0 : BFormula.leafCount G 0 = 1
      · exact ⟨0, by simp, h0⟩
      by_cases h2 : BFormula.leafCount G 2 = 1
      · exact ⟨2, by simp, h2⟩
      have h3 : BFormula.leafCount G 3 = 1 := by omega
      exact ⟨3, by simp, h3⟩
    · have p0 := hpos 0 (by simp)
      have p1 := hpos 1 (by simp)
      have p3 := hpos 3 (by simp)
      by_cases h0 : BFormula.leafCount G 0 = 1
      · exact ⟨0, by simp, h0⟩
      by_cases h1 : BFormula.leafCount G 1 = 1
      · exact ⟨1, by simp, h1⟩
      have h3 : BFormula.leafCount G 3 = 1 := by omega
      exact ⟨3, by simp, h3⟩
    · have p0 := hpos 0 (by simp)
      have p1 := hpos 1 (by simp)
      have p2 := hpos 2 (by simp)
      by_cases h0 : BFormula.leafCount G 0 = 1
      · exact ⟨0, by simp, h0⟩
      by_cases h1 : BFormula.leafCount G 1 = 1
      · exact ⟨1, by simp, h1⟩
      have h2 : BFormula.leafCount G 2 = 1 := by omega
      exact ⟨2, by simp, h2⟩

  rcases hj with ⟨j, hji, hjone⟩
  rcases UniquePath.exists_of_leafCount_one G j hjone with ⟨P, hP⟩
  have hsz := UniquePath.leafSize_eq_one_add_siblingSize hP
  have hsib3 : P.siblingSize ≤ 3 := by omega

  have hderivSem : ∀ x,
      bderiv (BFormula.eval G) j x =
      bderiv (Dmodel i) j x := by
    intro x
    unfold bderiv
    have h0 := hsem (setVar x j false)
    have h1 := hsem (setVar x j true)
    revert h0 h1
    cases BFormula.eval G (setVar x j false) <;>
      cases BFormula.eval G (setVar x j true) <;>
      cases Dmodel i (setVar x j false) <;>
      cases Dmodel i (setVar x j true) <;>
      cases pol <;> simp_all

  have hD2nc : Nonconstant (bderiv (Dmodel i) j) := by
    have hs := others_spec i
    rcases hs.2.2.2.2.2.2 j hji with rfl | rfl | rfl
    · refine ⟨mkOthers i false false false,
        mkOthers i false true true, ?_⟩
      simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    · refine ⟨mkOthers i false false false,
        mkOthers i true false true, ?_⟩
      simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    · refine ⟨mkOthers i false false false,
        mkOthers i true true false, ?_⟩
      simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]

  have hAndNc : Nonconstant P.andValue := by
    rcases hD2nc with ⟨x, y, hxy⟩
    refine ⟨x, y, ?_⟩
    rw [← UniquePath.deriv_eq_andValue hP,
        ← UniquePath.deriv_eq_andValue hP,
        hderivSem, hderivSem]
    exact hxy

  have hfactor2 :
      ∀ S ∈ P.andSibs,
        Nonconstant (PathSummary.factorValue S) →
        2 ≤ S.formula.leafSize := by
    intro S hS hnc
    apply Classical.byContradiction
    intro hlt
    have hle1 : S.formula.leafSize ≤ 1 := by omega
    have hs1 : S.formula.leafSize = 1 := by
      have hp := BFormula.leafSize_pos S.formula
      omega
    rcases BFormula.leafSize_eq_one_iff.mp hs1 with ⟨k, hk⟩
    have hkj : k ≠ j := by
      intro h
      subst k
      have hz := UniquePath.andSibling_avoids_path_var hP hS
      simp [BFormula.leafCount, hk] at hz
    have hki : k ≠ i := by
      have hk0 := (sibling_avoids_of_parent_zero hP havoid).1 S hS
      intro h
      subst k
      simp [BFormula.leafCount, hk] at hk0

    rcases hnc with ⟨x, y, hxy⟩
    apply hxy
    have hs := others_spec i
    rcases hs.2.2.2.2.2.2 j hji with hj1 | hj2 | hj3
    · subst j
      rcases hs.2.2.2.2.2.2 k hki with hk1 | hk2 | hk3
      · exact False.elim (hkj hk1)
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o1 i)
              (mkOthers i false (z (o2 i)) false) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o2, mkOthers_o3,
            hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o2] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o2 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o2 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o1 i)
              (mkOthers i false false (z (o3 i))) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o2, mkOthers_o3,
            hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o3] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o3 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o3 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
    · subst j
      rcases hs.2.2.2.2.2.2 k hki with hk1 | hk2 | hk3
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o2 i)
              (mkOthers i (z (o1 i)) false false) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o3,
            hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o1] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o1 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o1 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
      · exact False.elim (hkj hk2)
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o2 i)
              (mkOthers i false false (z (o3 i))) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o3,
            hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o3] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o3 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o3 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
    · subst j
      rcases hs.2.2.2.2.2.2 k hki with hk1 | hk2 | hk3
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o3 i)
              (mkOthers i (z (o1 i)) false false) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o2,
            hs.2.2.2.2.1, hs.2.2.2.2.2.1]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o1] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o1 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o1 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
      · subst k
        have point (z : Fin 4 → Bool) :
            bderiv (Dmodel i) (o3 i)
              (mkOthers i false (z (o2 i)) false) = true := by
          simp [bderiv, Dmodel, Dbool, setVar, mkOthers_o1, mkOthers_o2,
            hs.2.2.2.2.1, hs.2.2.2.2.2.1]
        have fx := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point x)
        have fy := UniquePath.andValue_true_of_mem P hS
          (by rw [← UniquePath.deriv_eq_andValue hP, hderivSem]; exact point y)
        simp [PathSummary.factorValue, BFormula.eval, hk, mkOthers_o2] at fx fy
        rcases Bool.eq_false_or_eq_true (x (o2 i)) with hx0 | hx0 <;>
          rcases Bool.eq_false_or_eq_true (y (o2 i)) with hy0 | hy0 <;>
          rcases Bool.eq_false_or_eq_true S.polarity with hp0 | hp0 <;>
          simp_all [PathSummary.factorValue, BFormula.eval]
      · exact False.elim (hkj hk3)

  have hAndSize : 2 ≤ P.andSize := by
    have hncPos := ncCount_pos_of_andValue_nonconstant P hAndNc
    have hbound := andSize_ge_mul_ncCount P 2 hfactor2
    omega

  have hxor1 : P.xorSize ≤ 1 := by
    unfold PathSummary.siblingSize at hsib3
    omega

  have hsimple := xorValue_simple_avoids_two hP havoid hxor1

  have cof (x : Fin 4 → Bool)
      (hd : bderiv (Dmodel i) j x = true) :
      xor (P.xorValue x) pol = Dmodel i (setVar x j false) := by
    have hdG : bderiv (BFormula.eval G) j x = true := by
      rw [hderivSem]
      exact hd
    have hc := UniquePath.zero_cofactor_eq_xorValue_of_deriv_one hP x hdG
    have hs := hsem (setVar x j false)
    rw [hc] at hs
    exact hs

  have hs := others_spec i
  rcases hs.2.2.2.2.2.2 j hji with hj1 | hj2 | hj3
  · subst j
    let p00 := mkOthers i false false false
    let p01 := mkOthers i false false true
    let p10 := mkOthers i false true false
    have h00 : bderiv (Dmodel i) (o1 i) p00 = true := by
      simp [p00, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    have h01 : bderiv (Dmodel i) (o1 i) p01 = true := by
      simp [p01, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    have h10 : bderiv (Dmodel i) (o1 i) p10 = true := by
      simp [p10, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    have c00 := cof p00 h00
    have c01 := cof p01 h01
    have c10 := cof p10 h10
    have v00 : Dmodel i (setVar p00 (o1 i) false) = true := by
      simp [p00, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    have v01 : Dmodel i (setVar p01 (o1 i) false) = false := by
      simp [p01, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    have v10 : Dmodel i (setVar p10 (o1 i) false) = false := by
      simp [p10, Dmodel, Dbool, setVar,
        mkOthers_o2, mkOthers_o3,
        hs.2.2.2.1.symm, hs.2.2.2.2.1.symm]
    rcases hsimple with ⟨b0, hb0⟩ | ⟨k, hkJ, hkI, b0, hb0⟩
    · rw [hb0] at c00 c01
      rw [v00] at c00
      rw [v01] at c01
      cases b0 <;> cases pol <;> simp_all
    · rcases hs.2.2.2.2.2.2 k hkI with hk1 | hk2 | hk3
      · exact False.elim (hkJ hk1)
      · subst k
        rw [hb0] at c00 c01
        rw [v00] at c00
        rw [v01] at c01
        simp [p00, p01, mkOthers_o2] at c00 c01
        cases b0 <;> cases pol <;> simp_all
      · subst k
        rw [hb0] at c00 c10
        rw [v00] at c00
        rw [v10] at c10
        simp [p00, p10, mkOthers_o3] at c00 c10
        cases b0 <;> cases pol <;> simp_all
  · subst j
    -- The same 00/01/10 argument, now with o2 fixed to zero.
    let p00 := mkOthers i false false false
    let p01 := mkOthers i false false true
    let p10 := mkOthers i true false false
    have h00 : bderiv (Dmodel i) (o2 i) p00 = true := by
      simp [p00, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    have h01 : bderiv (Dmodel i) (o2 i) p01 = true := by
      simp [p01, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    have h10 : bderiv (Dmodel i) (o2 i) p10 = true := by
      simp [p10, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    have c00 := cof p00 h00
    have c01 := cof p01 h01
    have c10 := cof p10 h10
    have v00 : Dmodel i (setVar p00 (o2 i) false) = true := by
      simp [p00, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    have v01 : Dmodel i (setVar p01 (o2 i) false) = false := by
      simp [p01, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    have v10 : Dmodel i (setVar p10 (o2 i) false) = false := by
      simp [p10, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o3,
        hs.2.2.2.1, hs.2.2.2.2.2.1.symm]
    rcases hsimple with ⟨b0, hb0⟩ | ⟨k, hkJ, hkI, b0, hb0⟩
    · rw [hb0] at c00 c01
      rw [v00] at c00
      rw [v01] at c01
      cases b0 <;> cases pol <;> simp_all
    · rcases hs.2.2.2.2.2.2 k hkI with hk1 | hk2 | hk3
      · subst k
        rw [hb0] at c00 c01
        rw [v00] at c00
        rw [v01] at c01
        simp [p00, p01, mkOthers_o1] at c00 c01
        cases b0 <;> cases pol <;> simp_all
      · exact False.elim (hkJ hk2)
      · subst k
        rw [hb0] at c00 c10
        rw [v00] at c00
        rw [v10] at c10
        simp [p00, p10, mkOthers_o3] at c00 c10
        cases b0 <;> cases pol <;> simp_all
  · subst j
    -- The same argument with o3 fixed to zero.
    let p00 := mkOthers i false false false
    let p01 := mkOthers i false true false
    let p10 := mkOthers i true false false
    have h00 : bderiv (Dmodel i) (o3 i) p00 = true := by
      simp [p00, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    have h01 : bderiv (Dmodel i) (o3 i) p01 = true := by
      simp [p01, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    have h10 : bderiv (Dmodel i) (o3 i) p10 = true := by
      simp [p10, bderiv, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    have c00 := cof p00 h00
    have c01 := cof p01 h01
    have c10 := cof p10 h10
    have v00 : Dmodel i (setVar p00 (o3 i) false) = true := by
      simp [p00, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    have v01 : Dmodel i (setVar p01 (o3 i) false) = false := by
      simp [p01, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    have v10 : Dmodel i (setVar p10 (o3 i) false) = false := by
      simp [p10, Dmodel, Dbool, setVar,
        mkOthers_o1, mkOthers_o2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1]
    rcases hsimple with ⟨b0, hb0⟩ | ⟨k, hkJ, hkI, b0, hb0⟩
    · rw [hb0] at c00 c01
      rw [v00] at c00
      rw [v01] at c01
      cases b0 <;> cases pol <;> simp_all
    · rcases hs.2.2.2.2.2.2 k hkI with hk1 | hk2 | hk3
      · subst k
        rw [hb0] at c00 c01
        rw [v00] at c00
        rw [v01] at c01
        simp [p00, p01, mkOthers_o1] at c00 c01
        cases b0 <;> cases pol <;> simp_all
      · subst k
        rw [hb0] at c00 c10
        rw [v00] at c00
        rw [v10] at c10
        simp [p00, p10, mkOthers_o2] at c00 c10
        cases b0 <;> cases pol <;> simp_all
      · exact False.elim (hkJ hk3)

theorem M40_zero_cofactor_not_simple_on_D_support
    (i : Fin 4) :
    ¬ (∃ b : Bool, ∀ x,
        Dmodel i x = true → M40 (setVar x i false) = b) ∧
    (∀ k : Fin 4, k ≠ i →
      ¬ (∃ b : Bool, ∀ x,
          Dmodel i x = true →
          M40 (setVar x i false) = xor (x k) b)) := by
  constructor
  · rintro ⟨b, hb⟩
    let p0 := mkOthers i false false false
    let p2 := mkOthers i false true true
    have hD0 : Dmodel i p0 = true := by
      simp [p0, Dmodel_mkOthers, Dbool]
    have hD2 : Dmodel i p2 = true := by
      simp [p2, Dmodel_mkOthers, Dbool]
    have h0 := hb p0 hD0
    have h2 := hb p2 hD2
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [p0, p2, M40, setVar, lift4, MOD, popcountBelow,
        mkOthers, o1, o2, o3] at h0 h2 <;>
      cases b <;> simp_all <;> revert h2 <;> decide
  · intro k hki
    rintro ⟨b, hb⟩
    have hs := others_spec i
    rcases hs.2.2.2.2.2.2 k hki with hk1 | hk2 | hk3
    · subst k
      let p0 := mkOthers i false false false
      let p2 := mkOthers i false true true
      have hD0 : Dmodel i p0 = true := by simp [p0, Dmodel_mkOthers, Dbool]
      have hD2 : Dmodel i p2 = true := by simp [p2, Dmodel_mkOthers, Dbool]
      have h0 := hb p0 hD0
      have h2 := hb p2 hD2
      have heq : p0 (o1 i) = p2 (o1 i) := by simp [p0, p2, mkOthers_o1]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [p0, p2, M40, setVar, lift4, MOD, popcountBelow,
          mkOthers, o1, o2, o3] at h0 h2 <;>
        cases b <;> simp_all <;> revert h2 <;> decide
    · subst k
      let p0 := mkOthers i false false false
      let p2 := mkOthers i true false true
      have hD0 : Dmodel i p0 = true := by simp [p0, Dmodel_mkOthers, Dbool]
      have hD2 : Dmodel i p2 = true := by simp [p2, Dmodel_mkOthers, Dbool]
      have h0 := hb p0 hD0
      have h2 := hb p2 hD2
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [p0, p2, M40, setVar, lift4, MOD, popcountBelow,
          mkOthers, o1, o2, o3] at h0 h2 <;>
        cases b <;> simp_all <;> revert h2 <;> decide
    · subst k
      let p0 := mkOthers i false false false
      let p2 := mkOthers i true true false
      have hD0 : Dmodel i p0 = true := by simp [p0, Dmodel_mkOthers, Dbool]
      have hD2 : Dmodel i p2 = true := by simp [p2, Dmodel_mkOthers, Dbool]
      have h0 := hb p0 hD0
      have h2 := hb p2 hD2
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [p0, p2, M40, setVar, lift4, MOD, popcountBelow,
          mkOthers, o1, o2, o3] at h0 h2 <;>
        cases b <;> simp_all <;> revert h2 <;> decide

theorem MOD40_seven_leaf_formula_impossible
    (F : BFormula (Fin 4))
    (i : Fin 4)
    (hone : BFormula.leafCount F i = 1)
    (htwo :
      ∀ j : Fin 4, j ≠ i →
        BFormula.leafCount F j = 2)
    (hsem :
      ∀ x : Fin 4 → Bool,
        BFormula.eval F x =
          MOD 3 0 4 (lift4 x)) :
    False := by
  have hsize7 := leafSize_eq_seven_of_profile F i hone htwo
  rcases UniquePath.exists_of_leafCount_one F i hone with ⟨P, hP⟩
  have hsib := UniquePath.leafSize_eq_one_add_siblingSize hP
  have hsib6 : P.siblingSize = 6 := by omega

  have hderiv : ∀ x,
      bderiv (BFormula.eval F) i x = Dmodel i x := by
    intro x
    unfold bderiv
    rw [hsem, hsem]
    exact M40_deriv_eq_Dmodel i x

  have hAndEq : ∀ x, P.andValue x = Dmodel i x := by
    intro x
    rw [← UniquePath.deriv_eq_andValue hP]
    exact hderiv x

  have hAndNc : Nonconstant P.andValue := by
    rcases Dmodel_nonconstant i with ⟨x, y, hxy⟩
    exact ⟨x, y, by simpa [hAndEq x, hAndEq y] using hxy⟩

  have hfactor3 :
      ∀ S ∈ P.andSibs,
        Nonconstant (PathSummary.factorValue S) →
        3 ≤ S.formula.leafSize := by
    intro S hS hnc
    apply Classical.byContradiction
    intro hlt
    have hle2 : S.formula.leafSize ≤ 2 := by omega
    have hav := UniquePath.andSibling_avoids_path_var hP hS
    have htrue : ∀ x, Dmodel i x = true →
        PathSummary.factorValue S x = true := by
      intro x hx
      apply UniquePath.andValue_true_of_mem P hS
      rw [hAndEq]
      exact hx
    have hall := factor_constant_true_of_small_on_D_support
      i S hav hle2 htrue
    rcases hnc with ⟨x, y, hxy⟩
    apply hxy
    rw [hall x, hall y]

  have hncPos := ncCount_pos_of_andValue_nonconstant P hAndNc
  have hnc1 : 1 ≤ ncCount P.andSibs := by omega

  have hxor1 : P.xorSize ≤ 1 := by
    by_cases h2 : 2 ≤ ncCount P.andSibs
    · have hA6 := andSize_ge_mul_ncCount P 3 hfactor3
      unfold PathSummary.siblingSize at hsib6
      omega
    · have hncEq : ncCount P.andSibs = 1 := by omega
      have huniq := unique_nonconstant_factor_of_ncCount_one
        P.andSibs hncEq hAndNc
      rcases huniq with ⟨S, hS, hSnc, hprod⟩
      have hav := UniquePath.andSibling_avoids_path_var hP hS
      have hSsem : ∀ x,
          xor (BFormula.eval S.formula x) S.polarity = Dmodel i x := by
        intro x
        change PathSummary.factorValue S x = Dmodel i x
        rw [← hprod x]
        exact hAndEq x
      have hS5 := D_leaf_lower S.formula i S.polarity hav hSsem
      have hmem : S.formula.leafSize ∈
          P.andSibs.map (fun T => T.formula.leafSize) :=
        List.mem_map.mpr ⟨S, hS, rfl⟩
      have hAle : S.formula.leafSize ≤ P.andSize :=
        nat_mem_le_sum hmem
      unfold PathSummary.siblingSize at hsib6
      omega

  have hsimple := xorValue_simple_of_xorSize_le_one hP hxor1

  have hcof : ∀ x, Dmodel i x = true →
      BFormula.eval F (setVar x i false) = P.xorValue x := by
    intro x hx
    apply UniquePath.zero_cofactor_eq_xorValue_of_deriv_one hP x
    rw [hderiv]
    exact hx

  have hnot := M40_zero_cofactor_not_simple_on_D_support i
  rcases hsimple with ⟨b, hb⟩ | ⟨k, hki, b, hb⟩
  · apply hnot.1
    refine ⟨b, ?_⟩
    intro x hx
    unfold M40
    rw [← hsem]
    rw [hcof x hx, hb x]
  · apply hnot.2 k hki
    refine ⟨b, ?_⟩
    intro x hx
    unfold M40
    rw [← hsem]
    rw [hcof x hx, hb x]

end MOD40FormulaObstructionDraft
