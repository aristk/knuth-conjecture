import KnuthConjecture.Network.Phase
import KnuthConjecture.Network.Row

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {v w : Values} {R : Rows} {f : Nat → Nat} {g : Nat → Bool}

/-- Substitution preserves the row equations even when wires agree only up to phase. -/
theorem Holds.rename (h : Holds D v R)
    (hf : ∀ i ∈ R.flatten, Same D (wire w (f i)) (wire v i)) :
    Holds D w (R.map (fun r => r.map f)) := by
  have he : Holds D (fun x i => w x (f i)) R := h.congr hf
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  unfold par
  simp only [par_map]
  exact he r hr

#print axioms Holds.rename

/-- Filtering out fixed signals changes a row by a constant phase. -/
theorem Holds.trim (h : Holds D v R)
    (hg : ∀ i ∈ R.flatten, g i = false → Fixed D (wire v i)) :
    Holds D v (R.map (fun r => r.filter g)) := by
  have he : Holds D (fun x i => if g i then v x i else false) R := by
    apply h.congr
    intro i hi
    change Same D (fun x => if g i then v x i else false) (wire v i)
    cases e : g i with
    | false => exact (Fixed.const D false).same (hg i hi e)
    | true => exact Same.refl D (wire v i)
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  unfold par
  simp only [par_filter]
  exact he r hr

#print axioms Holds.trim

theorem Holds.drop (h : Holds D v R) {Q : List Nat}
    (hg : ∀ i ∈ Q, Fixed D (wire v i)) :
    Holds D v (R.map (fun r => r.filter (fun i => !Q.contains i))) := by
  apply h.trim
  intro i _ hi
  exact hg i (by simpa using hi)

#print axioms Holds.drop

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {v : Values} {R : Rows} {q p : Nat} {a b : Row}

theorem Holds.replace_row (h : Holds D v (a :: R))
    (he : ∀ z : Bits, parityOver a z = parityOver b z) : Holds D v (b :: R) := by
  intro r hr
  rcases List.mem_cons.mp hr with heq | hr
  · subst r
    have eq : par v a = par v b := funext (fun x => he (v x))
    rw [← eq]
    exact h _ List.mem_cons_self
  · exact h _ (List.mem_cons_of_mem _ hr)

#print axioms Holds.replace_row

theorem Holds.perm_row (h : Holds D v (a :: R)) (hp : a.Perm b) : Holds D v (b :: R) :=
  h.replace_row (par_perm hp)

#print axioms Holds.perm_row

theorem Holds.cancel (h : Holds D v ((q :: q :: a) :: R)) : Holds D v (a :: R) := by
  apply h.replace_row
  intro z
  change xor (z q) (xor (z q) (parityOver a z)) = parityOver a z
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

#print axioms Holds.cancel

/-- The two row phases add, and the two copies of the shared wire cancel. -/
theorem Holds.glue (h : Holds D v ((q :: a) :: (q :: b) :: R)) :
    Holds D v ((a ++ b) :: R) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have eq : par v (a ++ b) = fun x => xor (par v (q :: a) x) (par v (q :: b) x) := by
      funext x
      change parityOver (a ++ b) (v x) =
        xor (xor (v x q) (parityOver a (v x))) (xor (v x q) (parityOver b (v x)))
      rw [xor_exchange, Bool.xor_self, Bool.false_xor, par_append]
    rw [eq]
    exact (h _ List.mem_cons_self).xor (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

#print axioms Holds.glue

theorem Holds.single (h : Holds D v ([q] :: R)) : Fixed D (wire v q) := by
  have eq : wire v q = par v [q] := by
    funext x
    exact (Bool.xor_false (v x q)).symm
  rw [eq]
  exact h _ List.mem_cons_self

#print axioms Holds.single

theorem Holds.pair (h : Holds D v ([q, p] :: R)) : Same D (wire v q) (wire v p) := by
  have eq : (fun x => xor (wire v q x) (wire v p x)) = par v [q, p] := by
    funext x
    exact congrArg (xor (v x q)) (Bool.xor_false (v x p)).symm
  unfold Same
  rw [eq]
  exact h _ List.mem_cons_self

#print axioms Holds.pair

end KnuthNet
