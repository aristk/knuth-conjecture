import KnuthConjecture.Network.PairEnd

set_option autoImplicit false

/-! # The five conclusions of Chapter 1, §3

The rank induction carries a symmetry statement with a condition on AND
ports. Recover the alternative for an arbitrary normalized equality here.
All port assertions concern the network supplied by the caller.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- The alternative in R. The constructors of `Fragment` give two private
pairs, a selector, or a pair with a second route through the mixer. -/
theorem Equality.la_or_fragment (h : Equality σ n a) (ih : Below RankClaims σ)
    (st : SymmetryStep σ) (hb : Balanced σ) :
    LA n ∨ ∃ X A B, Fragment σ n a X A B := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  have hp : ¬AndPorts n := fun p => hn (h.labels_all ih st hb p)
  exact (h.obstructed ih hb hn).fragment hp

/-- A, B and read rank, followed by P and R for the original network.
Optimality at equality follows from A since the exception has potential
fourteen. No induction hypothesis or minimality assumption is needed. -/
theorem manuscript (hi : Inst37 σ) :
    Lower σ ∧ Paid σ ∧ FullRank σ ∧
    ∀ n a, Fit σ n → Basic n → Reads σ n a →
      16 ≤ phi11 σ → phi11 σ = (n.price : Int) + 6 →
      (Aligned σ ∧ Ports σ n a) ∧
      (Balanced σ → LA n ∨ ∃ X A B, Fragment σ n a X A B) := by
  have h := main_step.claims hi
  have ih : Below RankClaims σ := fun _ ht _ => main_step.claims ht
  refine ⟨h.lower, paid_of_lower hi h.lower ih.lower,
    fullRank_of_lower hi h.lower ih.lower, ?_⟩
  intro n a fit basic reads large price
  have opt := fit.opt_of_low (nonconstant hi (by omega)) (fun t ht => by
    rcases h.lower t ht with hb | ⟨e, _⟩
    · omega
    have := e.phi hi
    omega)
  have he : Equality σ n a :=
    ⟨hi, large, price, opt, basic, reads, ih.lower, ih.lower.fullRank⟩
  exact ⟨⟨h.balance n a he, h.ports n a he⟩, he.la_or_fragment ih h.symmetry⟩

#print axioms manuscript

end KnuthNet
