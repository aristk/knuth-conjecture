import KnuthConjecture.Network.ThreeInputs

set_option autoImplicit false

/-! # A control and three symmetric inputs

A positive quadruple contributes zero except at the two constant
words. To exclude four gates, identify the two operands of the first
XOR. There are just two diagonals, depending on whether the control
bit occurs in the pair.
-/

namespace KnuthNet.Restriction

abbrev Quad := Bool × Trio

def W (t : Quad) := t.1
def A (t : Quad) := X t.2
def B (t : Quad) := Y t.2
def C (t : Quad) := Z t.2
def quad := [W,A,B,C]

variable {f : Quad → Bool} {d : Nat}

/-- Two types of pair occur in a list with one distinguished entry. -/
theorem first_or_rest {ι : Type} {T R : List ι} {w a b : ι}
    (h : (w :: T).Perm (a :: b :: R)) :
    w = a ∧ T.Perm (b :: R) ∨ w = b ∧ T.Perm (a :: R) ∨
      ∃ V, T.Perm (a :: b :: V) ∧ R.Perm (w :: V) := by
  have hw := h.mem_iff.mp List.mem_cons_self
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl ⟨rfl, h.cons_inv⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (.inl ⟨rfl, (h.trans (.swap _ _ _)).cons_inv⟩)
  classical
  have hv := List.perm_cons_erase hw
  refine .inr (.inr ⟨_, ?_, hv⟩)
  exact (((h.trans ((hv.cons b).cons a)).trans ((List.Perm.swap _ _ _).cons a)).trans
    (.swap _ _ _)).cons_inv

/-- It suffices to check a pair of data bits and a pair containing
    the control. The three data bits are interchangeable. -/
theorem symmetric_four (swap : ∀ w x y z, f (w,x,y,z) = f (w,y,x,z))
    (last : ∀ w x y z, f (w,x,y,z) = f (w,x,z,y))
    (two : Diagonal f A B [W,C] d) (one : Diagonal f W A [B,C] d) :
    ∀ a b R, quad.Perm (a :: b :: R) → Diagonal f a b R d := by
  let P (a b : Quad → Bool) (R : List (Quad → Bool)) :=
    Diagonal f a b (W :: R) d ∧ Diagonal f W a (b :: R) d
  have ren {a b c : Quad → Bool} (t : Quad → Quad)
      (hw : W ∘ t = W) (ha : a ∘ t = A) (hb : b ∘ t = B) (hc : c ∘ t = C)
      (hf : f ∘ t = f) : P a b [c] := by
    constructor
    · apply Diagonal.sample t
      simp only [pull, List.map_cons, List.map_nil, hw, ha, hb, hc, hf]
      exact two
    apply Diagonal.sample t
    simp only [pull, List.map_cons, List.map_nil, hw, ha, hb, hc, hf]
    exact one
  have all (a b R) (hp : [A,B,C].Perm (a :: b :: R)) : P a b R := by
    refine perm_three hp P ⟨two,one⟩
      (ren (fun t => (W t,B t,A t,C t)) rfl rfl rfl rfl ?_)
      (ren (fun t => (W t,A t,C t,B t)) rfl rfl rfl rfl ?_)
      (ren (fun t => (W t,B t,C t,A t)) rfl rfl rfl rfl ?_)
      (ren (fun t => (W t,C t,A t,B t)) rfl rfl rfl rfl ?_)
      (ren (fun t => (W t,C t,B t,A t)) rfl rfl rfl rfl ?_)
    · exact funext fun _ => swap _ _ _ _
    · exact funext fun _ => last _ _ _ _
    · exact funext fun _ => (last _ _ _ _).trans (swap _ _ _ _)
    · exact funext fun _ => (swap _ _ _ _).trans (last _ _ _ _)
    exact funext fun _ => (swap _ _ _ _).trans ((last _ _ _ _).trans (swap _ _ _ _))
  have ctrl (a R) (hp : [A,B,C].Perm (a :: R)) : Diagonal f W a R d := by
    cases R with
    | nil => have := hp.length_eq; simp at this
    | cons b R => exact (all a b R hp).2
  intro a b R pp
  rcases first_or_rest pp with ⟨rfl,hp⟩ | ⟨rfl,hp⟩ | ⟨V,h,hp⟩
  · exact ctrl _ _ hp
  · exact (ctrl _ _ hp).swap
  exact (all _ _ _ h).1.perm hp.symm

def control (c : Bool) (s : Quad) :=
  if c then
    if W s then !agree3 (A s) (B s) (C s) else !(A s || B s || C s)
  else agree3 (A s) (B s) (C s) && (W s == A s)

theorem control.swap (c w x y z : Bool) : control c (w,x,y,z) = control c (w,y,x,z) := by
  by_cases h : x = y
  · rw [h]
  simp only [control, W, A, B, C, X, Y, Z, agree3.swap x y z, Bool.or_comm x y]
  have no : agree3 y x z = false := Bool.eq_false_iff.mpr (by simp [agree3, Ne.symm h])
  simp [no]

theorem control.last (c w x y z : Bool) : control c (w,x,y,z) = control c (w,x,z,y) := by
  simp only [control, W, A, B, C, X, Y, Z, agree3.last x y z, Bool.or_assoc, Bool.or_comm y z]

private def dataDiag (c x y w : Bool) := control c (w,x,x,y)
private def ctrlDiag (c x y z : Bool) := control c (x,x,y,z)

private theorem data_hard (c : Bool) : Lower (apply3 (dataDiag c)) trio 3 := by
  cases c
  · have eq : dataDiag false = agree3 := by
      funext x y w
      by_cases h : x = y
      · subst y
        simp [dataDiag, control, W, A, B, C, X, Y, Z, agree3, Bool.beq_comm]
      apply Bool.eq_iff_iff.mpr
      simp [dataDiag, control, W, A, B, C, X, Y, Z, agree3, h]
    rw [eq]
    exact equal_three
  -- For the data pair choose 00, 01, 11. For the other pairs
  -- choose 00, 01, 10. The three rows are !z, z, 0 in each case.
  apply three_rows
  · exact ⟨(false,false), (false,true), (true,true),
      ne_at false (Ne.symm Bool.false_ne_true), ne_at false (Ne.symm Bool.false_ne_true),
      ne_at true (Ne.symm Bool.false_ne_true)⟩
  all_goals exact ⟨(false,false), (false,true), (true,false),
    ne_at false (Ne.symm Bool.false_ne_true), ne_at false (Ne.symm Bool.false_ne_true),
    ne_at true (Ne.symm Bool.false_ne_true)⟩

private theorem ctrl_hard (c : Bool) : Lower (apply3 (ctrlDiag c)) trio 3 := by
  cases c
  · have eq : ctrlDiag false = agree3 := by
      funext x y z
      simp [ctrlDiag, control, W, A, B, C, X, Y, Z]
    rw [eq]
    exact equal_three
  -- The restricted function is majority of x, !y, !z.
  apply three_rows
  · exact ⟨(false,false), (false,true), (true,false),
      ne_at false (Ne.symm Bool.false_ne_true), ne_at true Bool.false_ne_true,
      ne_at false Bool.false_ne_true⟩
  · exact ⟨(false,false), (false,true), (true,false),
      ne_at false (Ne.symm Bool.false_ne_true), ne_at true Bool.false_ne_true,
      ne_at false Bool.false_ne_true⟩
  exact ⟨(false,false), (false,true), (true,true),
    ne_at false (Ne.symm Bool.false_ne_true), ne_at false (Ne.symm Bool.false_ne_true),
    ne_at true (Ne.symm Bool.false_ne_true)⟩

private theorem data_case (c : Bool) : Diagonal (control c) A B [W,C] 3 := by
  constructor
  · intro r
    let w := c || r
    refine ⟨(w,r,r,r), (w,!r,r,r), rfl, rfl, ?_, ?_⟩
    · simp [W,C,Z]
    cases c <;> cases r <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true
  · intro r
    let w := c || r
    refine ⟨(w,r,r,r), (w,r,!r,r), rfl, rfl, ?_, ?_⟩
    · simp [W,C,Z]
    rw [control.swap c w r (!r)]
    cases c <;> cases r <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true
  refine ⟨fun t => (Z t,X t,X t,Y t), rfl, ?_⟩
  exact (data_hard c).perm ((List.Perm.swap _ _ []).cons X)

private theorem control_case (c : Bool) : Diagonal (control c) W A [B,C] 3 := by
  constructor
  · intro r
    let k := !c && r
    refine ⟨(r,r,k,k), (!r,r,k,k), rfl, rfl, ?_, ?_⟩
    · simp [B,C]
    cases c <;> cases r <;> exact Ne.symm Bool.false_ne_true
  · intro r
    let k := !c && r
    refine ⟨(r,r,k,k), (r,!r,k,k), rfl, rfl, ?_, ?_⟩
    · simp [B,C,Y,Z]
    cases c <;> cases r <;> exact Ne.symm Bool.false_ne_true
  exact ⟨fun t => (X t,X t,Y t,Z t), rfl, ctrl_hard c⟩

theorem control_essential (c : Bool) : Essential (control c) quad :=
  essential_of_pairs (by decide) fun _ _ _ hp =>
    (symmetric_four (control.swap c) (control.last c) (data_case c) (control_case c)
      _ _ _ hp).left.essential

theorem control_lower (c : Bool) : Lower (control c) quad 5 :=
  by_diagonal (L := quad) (d := 3) rfl (by decide)
    (symmetric_four (control.swap c) (control.last c) (data_case c) (control_case c))

#print axioms control_lower

end KnuthNet.Restriction
