import KnuthConjecture.Small.L4SmallSpectrum30Triangle

set_option autoImplicit false

/-! # A quadratic with all three mixed terms

Take the difference in one coordinate by adding the two restrictions over
the two-element field. Every second difference is one at the origin. If
the third difference is zero, the opposite face has the same parity.

We use two consequences. Fixing one coordinate leaves both others essential.
Also, two inputs cannot be summarized by a single bit before reading the
third, since the two restrictions would have constant difference. -/

namespace ThreeFaces

abbrev Point := Nat → Bool
abbrev Signal := Point → Bool
abbrev Binary := Bool → Bool → Bool

def zero : Point := fun _ => false

def diff (i : Nat) (f : Signal) (x : Point) :=
  xor (f (updAt x i true)) (f (updAt x i false))

def clip (x : Point) : Point := fun i => if i < 3 then x i else false

variable {i j k : Nat} {f g : Signal}

theorem move (ne : i ≠ j) (x : Point) (a b) :
    updAt (updAt x i a) j b = updAt (updAt x j b) i a := by
  funext w
  by_cases h : w = i
  · simp [updAt,h,ne]
  simp [updAt,h]

theorem swap (ne : i ≠ j) (f : Signal) : diff i (diff j f) = diff j (diff i f) := by
  funext x
  simp only [diff, move ne, Bool.xor_assoc]
  rw [Bool.xor_left_comm (f (updAt (updAt x j false) i true))]

theorem diff_clip (hi : i < 3) (f : Signal) (x : Point) :
    diff i (f ∘ clip) x = diff i f (clip x) := by
  have eq (b) : clip (updAt x i b) = updAt (clip x) i b := by
    funext j
    by_cases h : j = i <;> simp [h,clip,updAt,hi]
  simp only [diff,Function.comp_apply,eq]

theorem pair02 (f : Signal) : pairCoeff02 f = diff 2 (diff 0 f) zero := by
  simp only [pairCoeff02,topCoeff,diff]
  rfl

theorem pair12 (f : Signal) : pairCoeff12 f = diff 2 (diff 1 f) zero := by
  simp only [pairCoeff12,topCoeff,diff]
  rfl

structure Triangle (f : Signal) : Prop where
  edge : ∀ i j, i < 3 → j < 3 → i ≠ j → diff j (diff i f) zero = true
  flat : diff 2 (diff 1 (diff 0 f)) zero = false

theorem triangle (h01 : pairCoeff01 f = true) (h02 : pairCoeff02 f = true)
    (h12 : pairCoeff12 f = true) (h3 : cubicCoeff012 f = false) : Triangle (f ∘ clip) := by
  have e01 : (0 : Nat) ≠ 1 := by decide
  have e02 : (0 : Nat) ≠ 2 := by decide
  have e12 : (1 : Nat) ≠ 2 := by decide
  have p01 : pairCoeff01 f = diff 1 (diff 0 f) zero := by
    simp only [pairCoeff01,topCoeff,diff,move e01]
    rfl
  rw [p01] at h01
  rw [pair02] at h02
  rw [pair12] at h12
  have p3 : cubicCoeff012 f = diff 2 (diff 1 (diff 0 f)) zero := by
    simp only [cubicCoeff012,topCoeff,diff,move e01,move e02,move e12]
    rfl
  rw [p3] at h3
  have base : clip zero = zero := by funext i; simp [clip,zero]
  have up (i j) (hj : j < 3) (ij : i < j) : diff j (diff i f) zero = true := by
    rcases show i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 by omega with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  have pull (i j) (hi : i < 3) (hj : j < 3) :
      diff j (diff i (f ∘ clip)) = diff j (diff i f) ∘ clip := by
    rw [show diff i (f ∘ clip) = diff i f ∘ clip from funext (diff_clip hi f)]
    exact funext (diff_clip hj _)
  constructor
  · intro i j hi hj ne
    rw [pull i j hi hj,Function.comp_apply,base]
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact up _ _ hj h
    rw [swap ne.symm]
    exact up _ _ hi h
  rw [pull 0 1 (by decide) (by decide),diff_clip (by decide),base,h3]

theorem third (i j : Nat) : ∃ k, k < 3 ∧ k ≠ i ∧ k ≠ j := by
  by_cases a : 0 = i ∨ 0 = j
  · by_cases b : 1 = i ∨ 1 = j
    · exact ⟨2,by omega⟩
    exact ⟨1,by omega⟩
  exact ⟨0,by omega⟩

namespace Triangle

variable (h : Triangle f)
include h

theorem cube (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    diff k (diff j (diff i f)) zero = false := by
  have asc (a b c) (ab : a < b) (bc : b < c) (hc : c < 3) :
      diff c (diff b (diff a f)) zero = false := by
    obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 := by omega
    exact h.flat
  have last (a b) (ab : a < b) (hb : b < 3) (ak : a ≠ k) (bk : b ≠ k) :
      diff k (diff b (diff a f)) zero = false := by
    by_cases bk' : b < k
    · exact asc _ _ _ ab bk' hk
    rw [swap (Ne.symm bk)]
    by_cases ak' : a < k
    · exact asc _ _ _ ak' (by omega) hb
    rw [swap (Ne.symm ak)]
    exact asc _ _ _ (by omega) ab hb
  rcases Nat.lt_or_gt_of_ne ij with e|e
  · exact last i j e hj ik jk
  rw [swap ij.symm]
  exact last j i e hi jk ik

/-- On either face obtained by fixing k, bit i still changes the answer. -/
theorem vary (hi : i < 3) (hk : k < 3) (ik : i ≠ k) (b : Bool) :
    ∃ x, x k = b ∧ diff i f x = true := by
  obtain ⟨j,hj,ji,jk⟩ := third i k
  let x := updAt zero k b
  have face : diff j (diff i f) x = true := by
    have low := h.edge i j hi hj ji.symm
    have base : updAt zero k false = zero := by funext l; simp [updAt,zero]
    have eq := h.cube hi hj hk ji.symm ik jk
    unfold diff at eq
    unfold diff at low
    cases b
    · simpa only [x,base,diff] using low
    rw [base,low,Bool.xor_true] at eq
    exact (Bool.not_eq_false' _).mp eq
  have change : ∃ t, diff i f (updAt x j t) = true := by
    by_cases e : diff i f (updAt x j true) = true
    · exact ⟨true,e⟩
    rw [diff,Bool.eq_false_iff.mpr e,Bool.false_xor] at face
    exact ⟨false,face⟩
  obtain ⟨t,ht⟩ := change
  exact ⟨_,by simp [x,updAt,jk.symm],ht⟩

end Triangle

/-- After any one input is fixed, both remaining inputs are essential. -/
structure Sensitive (f : Signal) : Prop where
  vary : ∀ {i k}, i < 3 → k < 3 → i ≠ k → ∀ b, ∃ x, x k = b ∧ diff i f x = true

theorem Triangle.sensitive (h : Triangle f) : Sensitive f := ⟨h.vary⟩

theorem Sensitive.plane (h : Sensitive f) (hk : k < 3) (b d : Bool) (e : ∀ x, x k = b → f x = d) : False := by
  obtain ⟨i,hi,ik,_⟩ := third k k
  obtain ⟨x,hx,ex⟩ := h.vary hi hk ik b
  rw [diff,e _ (by simp [updAt,ik.symm,hx]),e _ (by simp [updAt,ik.symm,hx]),
      Bool.xor_self] at ex
  contradiction

/-- An input, possibly complemented or constant. -/
def One (g : Signal) : Prop := ∃ i, i < 3 ∧ ∃ u : Bool → Bool, ∀ x, g x = u (x i)

/-- Any binary operation on two input bits. -/
def Two (g : Signal) : Prop :=
  ∃ i j, i < 3 ∧ j < 3 ∧ ∃ u : Binary, ∀ x, g x = u (x i) (x j)

/-- Combine the result of one binary operation with one input. -/
def Short (f : Signal) : Prop :=
  ∃ g t, Two g ∧ One t ∧ ∃ p : Binary, ∀ x, f x = p (g x) (t x)

/-- Every bit can be hidden by fixing a different one. -/
def Blocked (f : Signal) : Prop :=
  ∀ i, i < 3 → ∃ k, k < 3 ∧ k ≠ i ∧ ∃ b d, ∀ x, x k = b → f x = d

variable {p q : Signal}

theorem One.two (e : One g) : Two g := by
  obtain ⟨i,hi,u,hu⟩ := e
  exact ⟨i,i,hi,hi,fun a _ => u a,hu⟩

theorem One.pair (a : One p) (b : One q) (u : Binary)
    (e : ∀ x, f x = u (p x) (q x)) : Two f := by
  obtain ⟨i,hi,P,hP⟩ := a
  obtain ⟨j,hj,Q,hQ⟩ := b
  exact ⟨i,j,hi,hj,fun x y => u (P x) (Q y),by simp only [e,hP,hQ,implies_true]⟩

theorem Two.short (a : Two f) : Short f :=
  ⟨f,fun _ => false,a,⟨0,by decide,fun _ => false,fun _ => rfl⟩,fun x _ => x,fun _ => rfl⟩

theorem Short.post (a : Short g) (u : Bool → Bool) (e : ∀ x, f x = u (g x)) : Short f := by
  obtain ⟨v,w,hv,hw,T,H⟩ := a
  exact ⟨v,w,hv,hw,fun x y => u (T x y),fun x => (e x).trans (congrArg u (H x))⟩

structure Separated (f : Signal) : Prop extends Sensitive f where
  not_short : Short f → False

theorem Sensitive.not_two (h : Sensitive f) (e : Two f) : False := by
  obtain ⟨i,j,hi,_,u,E⟩ := e
  obtain ⟨k,hk,ki,kj⟩ := third i j
  obtain ⟨x,_,ex⟩ := h.vary hk hi ki false
  simp [diff,E,updAt,ki.symm,kj.symm] at ex

/-- On either face perpendicular to k, the output is a permutation of the
same intermediate bit. Its difference in direction k would be constant. -/
theorem Triangle.not_short (h : Triangle f) (e : Short f) : False := by
  obtain ⟨g,t,⟨i,j,hi,hj,U,hu⟩,⟨k,hk,V,hv⟩,T,ht⟩ := e
  by_cases ik : i = k
  · subst k
    exact h.sensitive.not_two ⟨i,j,hi,hj,fun a b => T (U a b) (V a),by simp [ht,hu,hv]⟩
  by_cases jk : j = k
  · subst k
    exact h.sensitive.not_two ⟨i,j,hi,hj,fun a b => T (U a b) (V b),by simp [ht,hu,hv]⟩
  have shifts (b) : T true (V b) = !(T false (V b)) := by
    apply Bool.eq_not_of_ne
    intro same
    apply h.sensitive.plane hk b (T false (V b))
    intro x hx
    rw [ht,hv,hx]
    cases g x
    · rfl
    exact same
  have fixed (x) : diff k f x = xor (T false (V true)) (T false (V false)) := by
    simp only [diff,ht,hu,hv,updAt,ite_eq_right ik,ite_eq_right jk,ite_true]
    cases U (x i) (x j)
    · rfl
    rw [shifts,shifts,Bool.not_xor_not]
  have change := h.edge k i hk hi (Ne.symm ik)
  rw [diff,fixed,fixed,Bool.xor_self] at change
  contradiction

theorem Triangle.separated (h : Triangle f) : Separated f := ⟨h.sensitive,h.not_short⟩

namespace Separated

variable (h : Separated f)
include h

/-- If the other branch sees at most two inputs, block the first branch
so that the missing input would disappear from the whole circuit. -/
theorem not_hidden (a : Blocked g) (b : One p) (c : One q)
    (T : Bool → Bool → Bool → Bool) (e : ∀ x, f x = T (g x) (p x) (q x)) : False := by
  obtain ⟨i,_,U,hu⟩ := b
  obtain ⟨j,_,V,hv⟩ := c
  obtain ⟨k,hk,ki,kj⟩ := third i j
  obtain ⟨l,hl,lk,r,d,eq⟩ := a k hk
  obtain ⟨x,hx,ex⟩ := h.vary hk hl lk.symm r
  rw [diff,e,e,eq _ (by simp [updAt,lk,hx]),eq _ (by simp [updAt,lk,hx])] at ex
  simp [hu,hv,updAt,ki.symm,kj.symm] at ex

theorem not_blocked (a : Blocked g) (b : Two p) (T : Binary)
    (e : ∀ x, f x = T (g x) (p x)) : False := by
  obtain ⟨i,j,hi,hj,U,hu⟩ := b
  exact h.not_hidden a (p := fun x => x i) (q := fun x => x j)
    ⟨i,hi,id,fun _ => rfl⟩ ⟨j,hj,id,fun _ => rfl⟩
    (fun s t u => T s (U t u)) (by simp [e,hu])

end Separated

end ThreeFaces
