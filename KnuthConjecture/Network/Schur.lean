import KnuthConjecture.Network.Minor
import KnuthConjecture.Network.Phase

set_option autoImplicit false

/-!
# Guessing and correcting phases in a reversible block

Solve the surviving equations with a zero guess on the deleted
columns. When each discarded equation has constant parity under the
guess, all signals agree with the original solution up to phase.
This works for every subdomain on which the parity test holds.
-/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {v w : Values} {Y X Z : List Nat} {R I J : Rows}

theorem extend_solution (h : Square Y R) (u : Bits) (b : Row → Bool) :
    ∃ z : Bits, (∀ i, i ∉ Y → z i = u i) ∧ ∀ r ∈ R, parityOver r z = b r := by
  obtain ⟨t, ht, he⟩ := h.solve (fun r => xor (b r) (parityOver r u))
  refine ⟨xorDir t u, fun i hi => by simp [xorDir, ht i hi], ?_⟩
  intro r hr
  unfold xorDir
  rw [parityOver_xor, he r hr, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

#print axioms extend_solution

theorem Holds.uniqueness (h : Square Y R) (hv : Holds D v R) (hw : Holds D w R)
    (hi : ∀ i, i ∉ Y → Same D (wire v i) (wire w i)) :
    ∀ i, Same D (wire v i) (wire w i) := by
  intro i
  apply Same.of_diff
  intro x hx y hy
  have he : xorDir (v x) (v y) = xorDir (w x) (w y) :=
    h.det.eq (fun j hj => (hi j hj).diff hx hy)
      (fun r hr => (hv.diff hx hy hr).trans (hw.diff hx hy hr).symm)
  exact congrFun he i

#print axioms Holds.uniqueness

structure Guess (Y X : List Nat) (J : Rows) (v w : Values) : Prop where
  off : ∀ i, i ∉ Y → ∀ x, w x i = v x i
  zero : ∀ i ∈ X, ∀ x, w x i = false
  keep : ∀ r ∈ J, ∀ x, parityOver r (w x) = parityOver r (v x)

theorem guess_exists (h : Square Y (I ++ J)) (hm : Minor Y I J X Z) (v : Values) :
    ∃ w, Guess Y X J v w := by
  let u : Values := fun x i => if i ∈ X then false else v x i
  have sol (x : Bits) := extend_solution hm.2.2.2 (u x) (fun r => parityOver r (v x))
  let w : Values := fun x => Classical.choose (sol x)
  have hw (x : Bits) : (∀ i, i ∉ Z → w x i = u x i) ∧
      ∀ r ∈ J, parityOver r (w x) = parityOver r (v x) := Classical.choose_spec (sol x)
  refine ⟨w, ?_, ?_, fun r hr x => (hw x).2 r hr⟩
  · intro i hi x
    have hh := mt hm.1.mem_iff.mpr hi
    simp only [List.mem_append, not_or] at hh
    rw [(hw x).1 i hh.2]
    simp [u, hh.1]
  · intro i hi x
    have hn : i ∉ Z := fun hz => (List.nodup_append.mp (hm.1.nodup_iff.mp h.cols)).2.2 i hi i hz rfl
    rw [(hw x).1 i hn]
    simp [u, hi]

#print axioms guess_exists

theorem Guess.holds (g : Guess Y X J v w) (hv : Holds D v J) : Holds D w J := by
  intro r hr
  have he : par w r = par v r := funext (g.keep r hr)
  rw [he]
  exact hv r hr

#print axioms Guess.holds

theorem Guess.correct (g : Guess Y X J v w) (h : Square Y (I ++ J))
    (hv : Holds D v (I ++ J)) (hi : Holds D w I) :
    (∀ i, Same D (wire v i) (wire w i)) ∧ ∀ i ∈ X, Fixed D (wire v i) := by
  have hj := g.holds (hv.subset fun _ ht => List.mem_append_right I ht)
  have hw : Holds D w (I ++ J) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hi r hr
    exact hj r hr
  have he := Holds.uniqueness h hv hw
    (fun i ho => Same.of_eq (fun x _ => (g.off i ho x).symm))
  exact ⟨he, fun i hx => (he i).fixed ⟨false, fun x _ => g.zero i hx x⟩⟩

#print axioms Guess.correct

theorem Guess.correct_of_ports (g : Guess Y X J v w) (h : Square Y (I ++ J))
    (hv : Holds D v (I ++ J))
    (hp : ∀ i ∈ I.flatten, i ∉ X → Fixed D (wire w i)) :
    (∀ i, Same D (wire v i) (wire w i)) ∧ ∀ i ∈ X, Fixed D (wire v i) := by
  apply g.correct h hv
  intro r hr
  apply Fixed.parity
  intro i hi
  by_cases hx : i ∈ X
  · exact ⟨false, fun x _ => g.zero i hx x⟩
  exact hp i (List.mem_flatten.mpr ⟨r, hr, hi⟩) hx

#print axioms Guess.correct_of_ports

end KnuthNet
