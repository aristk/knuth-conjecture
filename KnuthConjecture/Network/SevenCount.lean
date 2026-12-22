import KnuthConjecture.Network.SevenNet

set_option autoImplicit false

/-! # Counting accepting points from the two pair products -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

def color (p x y : Bool) := if x = p ∧ y = p then !p else p

/-- Subtracting the phase leaves one effective sign modulo three. -/
theorem color.sum (p x y : Bool) :
    (signZ x + signZ y + signZ (xor p (xor x y))) % 3 =
      (signZ p + signZ (color p x y)) % 3 := by
  by_cases hx : x = p
  · subst x
    by_cases hy : y = p
    · subst y
      simp [color,signZ_not]
      omega
    rw [Bool.eq_not_of_ne hy]
    simp [color,signZ_not]
    omega
  rw [Bool.eq_not_of_ne hx]
  simp [color,signZ_not]
  omega

/-- The fiber of a fixed color has size one or three. -/
def fiber (p z : Bool) : List (Bool × Bool) :=
  if p = z then [(!p,p),(p,!p),(!p,!p)] else [(p,p)]

theorem color.mem (p x y : Bool) : (x,y) ∈ fiber p (color p x y) := by
  by_cases h : x = p ∧ y = p
  · obtain ⟨rfl,rfl⟩ := h
    simp [color,fiber]
  rw [color,ite_eq_right h,fiber,ite_eq_left rfl]
  by_cases hx : x = p
  · rw [hx,Bool.eq_not_of_ne (show y ≠ p from fun hy => h ⟨hx,hy⟩)]
    simp
  rw [Bool.eq_not_of_ne hx]
  by_cases hy : y = p
  · simp [hy]
  simp [Bool.eq_not_of_ne hy]

def layer (p q z : Bool) : List (List Bool) :=
  (fiber p z).flatMap (fun x => (fiber q z).map (fun y => [x.1,x.2,y.1,y.2,z]))

theorem layer.size (p q z : Bool) :
    (layer p q z).length = (fiber p z).length * (fiber q z).length := by
  unfold layer
  induction fiber p z with
  | nil => simp
  | cons x L ih => simp [ih,Nat.add_mul,Nat.add_comm]

def cover (p q : Bool) := layer p q p ++ layer p q (!p)

theorem cover.size (p q : Bool) : (cover p q).length = if p = q then 10 else 6 := by
  rw [cover,List.length_append,layer.size,layer.size]
  by_cases h : p = q
  · simp [h,fiber]
  simp [Bool.eq_not_of_ne (Ne.symm h),fiber]

theorem cover.mem {p q x y a b z : Bool} (l : color p x y = z) (r : color q a b = z) :
    [x,y,a,b,z] ∈ cover p q := by
  have one : (x,y) ∈ fiber p z := l ▸ color.mem p x y
  have two : (a,b) ∈ fiber q z := r ▸ color.mem q a b
  have m : [x,y,a,b,z] ∈ layer p q z :=
    List.mem_flatMap.mpr ⟨(x,y),one,List.mem_map.mpr ⟨(a,b),two,rfl⟩⟩
  apply List.mem_append.mpr
  by_cases eq : z = p
  · exact .inl (eq ▸ m)
  exact .inr ((Bool.eq_not_of_ne eq) ▸ m)

#print axioms cover.size

end KnuthNet.Seven
