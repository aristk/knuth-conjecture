import KnuthConjecture.Network.FiveHeight

set_option autoImplicit false

/-! # Reversing the orientation of a five-term relation -/

namespace KnuthNet.Restriction.Pentad

open KnuthMatrix KnuthChart

def reverseAll (x : Quint) : Quint := (!Q x,opposite (R x))

theorem reverse :
    pull reverseAll (Q :: all true) = negList (Q :: all false) := by
  have he : D true ∘ reverseAll = fun t => !D false t := by
    funext x
    simp [D,reverseAll,R,opposite,product,quad,W,A,B,C,X,Y,Z]
  change Q ∘ reverseAll :: D true ∘ reverseAll :: pull reverseAll data = _
  rw [he]
  rfl

theorem rev (t) : task true false (reverseAll t) = xor false (price t) := by
  change (sumTest false (Q :: all true) ∘ reverseAll) t = _
  rw [sumTest.pull,reverse,Bool.false_xor,price,task,Bool.eq_iff_iff,sumTest,sumTest,
    decide_eq_true_iff,decide_eq_true_iff,negList.sum]
  simp;omega

theorem on_five (p c) : Lower (task p c) quint 8 := by
  cases c
  · cases p
    · exact free
    exact Lower.sample reverseAll free.all_neg .rfl ⟨false,rev⟩
  exact biased_free p

theorem on_six (p c) : Lower (task p c) (Q :: all p) 7 := by
  cases c
  · cases p
    · exact full
    exact Lower.sample reverseAll full.all_neg (.of_eq reverse.symm) ⟨false,rev⟩
  exact biased_all p

#print axioms on_five
#print axioms on_six

end KnuthNet.Restriction.Pentad
