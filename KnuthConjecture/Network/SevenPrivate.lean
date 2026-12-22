import KnuthConjecture.Network.SevenFixed

set_option autoImplicit false

/-! # The other product cannot involve three more variables -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open Block

variable {k : Int} {p q l r t : Bool}

def pairWord (p : Bool) : Word := ⟨true,true,p,false,false,false⟩
def nextWord (q l r t : Bool) : Word := ⟨l,false,q,true,r,t⟩

/-- Transmit the private bit. The other three bits and their product remain. -/
theorem long_tail (h : Cheap (Seven.test k (pairWord p) (nextWord q l true true))) : False := by
  let g (w : Quad) : Quint := (p,xor true (W w),A w,B w,C w)
  refine h.one (show quint.Perm (Q :: V :: data) from .refl _) g ⟨p,fun _ => rfl⟩ ?_
  have eq : Seven.test k (pairWord p) (nextWord q l true true) ∘ g =
      withTriple (k + signZ p) (xor q (l && p)) := by
    funext w
    rw [Bool.eq_iff_iff]
    simp [g,test,query,pairWord,nextWord,Q,W,A,B,C,X,Y,Z,Word.val,Word.side,Triple.val,
      withTriple,fourSum,fourth,signZ_not,Bool.xor_left_comm,Bool.xor_comm]
    omega
  rw [eq]
  exact (four_cost _ _).phase true

/-- Transmit the shared bit. This time it occurs in the product of three. -/
theorem long_cross (h : Cheap (Seven.test k (pairWord p) (nextWord q true true false))) : False := by
  let g (w : Quad) : Quint := (xor true (A w),p,B w,C w,W w)
  have pm : quint.Perm [V,J,Q,F,H] :=
    (List.Perm.swap _ _ _).trans ((List.perm_middle (a := J) (l₁ := [Q,F,H]) (l₂ := [])).cons _)
  refine h.one pm g ⟨p,fun _ => rfl⟩ ?_
  have eq : Seven.test k (pairWord p) (nextWord q true true false) ∘ g =
      withTriple (k + signZ p) (!q) := by
    funext w
    rw [Bool.eq_iff_iff]
    simp [g,test,query,pairWord,nextWord,Q,W,A,B,C,X,Y,Z,Word.val,Word.side,Triple.val,
      withTriple,fourSum,fourth,signZ_not,Bool.xor_left_comm,Bool.xor_comm]
    omega
  rw [eq]
  have rot : quad.Perm [A,W,B,C] := .swap _ _ _
  exact (((four_cost _ _).perm rot).phase true).perm (.swap _ _ _)

/-- Two disjoint pairs leave three free signs when each pair transmits. -/
theorem balanced (h : Cheap (Seven.test k (pairWord p) (nextWord q false true false))) :
    (k + signZ p + signZ q) % 3 = 0 := by
  apply Classical.byContradiction
  intro bad
  let g (w : Trio) : Quint := (xor true (X w),p,q,xor true (Y w),Z w)
  have pm : quint.Perm [V,F,Q,H,J] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  refine h.two pm g ⟨p,fun _ => rfl⟩ ⟨q,fun _ => rfl⟩ ?_
  have eq : Seven.test k (pairWord p) (nextWord q false true false) ∘ g =
      apply3 (Three.answer (k + signZ p + signZ q)) := by
    funext w
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply,test,query,apply3,Three.answer,decide_eq_true_iff]
    simp [g,pairWord,nextWord,Q,W,A,B,C,X,Y,Z,Word.val,Word.side,Triple.val,
      signZ_not,Bool.xor_left_comm,Bool.xor_comm]
    omega
  rw [eq]
  exact three_cost _ bad true true

/-- If two products share an input, transmit the first and fix the other endpoint. -/
theorem short_cross (h : Cheap (Seven.test k (pairWord p) (nextWord q true false false))) :
    False := by
  have bal (a : Bool) : (k + signZ p + signZ a + signZ (xor (xor q p) a)) % 3 = 0 := by
    apply Classical.byContradiction
    intro bad
    let g (w : Trio) : Quint := (p,xor true (X w),a,Y w,Z w)
    have pm : quint.Perm [Q,F,V,H,J] := (List.Perm.swap _ _ _).cons _
    refine h.two pm g ⟨p,fun _ => rfl⟩ ⟨a,fun _ => rfl⟩ ?_
    have eq : Seven.test k (pairWord p) (nextWord q true false false) ∘ g =
        apply3 (Three.answer (k + signZ p + signZ a + signZ (xor (xor q p) a))) := by
      funext w
      rw [Bool.eq_iff_iff]
      simp [g,test,query,pairWord,nextWord,Q,W,A,B,C,X,Y,Z,Word.val,Word.side,Triple.val,
        apply3,Three.answer,signZ_not,Bool.xor_left_comm,Bool.xor_comm]
      omega
    rw [eq]
    simpa only [Bool.false_xor,Function.comp_def] using! three_cost _ bad true false
  have b := bal false
  have c := bal true
  simp only [Bool.xor_false,Bool.xor_true,signZ_not,
    show signZ false = 1 from rfl,show signZ true = -1 from rfl] at b c
  have hp := signZ_pm p
  have ne : p ≠ q := by
    rintro rfl
    simp [show signZ false = 1 from rfl] at b c
    omega
  have nq := Bool.eq_not_of_ne ne.symm
  have kp : (k + signZ q) % 3 ≠ 0 := by rw [nq,signZ_not];omega
  let g (w : Trio) : Quint := (q,false,xor true (X w),Y w,Z w)
  refine h.two (show quint.Perm [Q,V,F,H,J] from .refl _) g ⟨q,fun _ => rfl⟩ ⟨false,fun _ => rfl⟩ ?_
  have eq : Seven.test k (pairWord p) (nextWord q true false false) ∘ g =
      apply3 (Three.answer (k + signZ q)) := by
    funext w
    rw [Bool.eq_iff_iff]
    simp [g,nq,test,query,pairWord,nextWord,Q,W,A,B,C,X,Y,Z,Word.val,Word.side,Triple.val,
      apply3,Three.answer,signZ_not,Bool.xor_comm]
    rw [show signZ false = 1 from rfl,show signZ true = -1 from rfl]
    omega
  rw [eq]
  simpa only [Bool.false_xor,Function.comp_def] using! three_cost _ kp true false

end KnuthNet.Seven
