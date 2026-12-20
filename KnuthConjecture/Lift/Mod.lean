import KnuthConjecture.Induction
import KnuthConjecture.Lift.OneGate
import KnuthConjecture.Lift.Compile

set_option autoImplicit false

namespace KnuthConjecture.Lift

/-- Complementation gives disjoint accepting sets for a noncritical
    residue. A selector between them realizes a critical residue. -/
theorem mod_lift {m s : Nat} (h : (m + s) % 3 ≠ 0) :
    (∀ x, ¬ (MOD 3 s m x = true ∧ MOD 3 s m (fun i => !x i) = true)) ∧
    ∃ (r : Nat) (b : Bool), (m + 1 + r) % 3 = 0 ∧ ∀ x : Nat → Bool,
      (if xor (x m) b then MOD 3 s m (fun i => !x i) else MOD 3 s m x) =
        MOD 3 r (m + 1) x := by
  constructor
  · intro x
    have := KnuthAnchor.popcount_compl m x
    simp only [MOD, decide_eq_true_eq]
    omega
  obtain ⟨r, b, hr, hb⟩ : ∃ (r : Nat) (b : Bool), (m + 1 + r) % 3 = 0 ∧
      r = s + (if b then 1 else 0) := by
    by_cases h2 : (m + s) % 3 = 2
    · exact ⟨s, false, by omega, rfl⟩
    exact ⟨s + 1, true, by omega, rfl⟩
  refine ⟨r, b, hr, fun x => ?_⟩
  have := KnuthAnchor.popcount_compl m x
  unfold MOD
  rw [popcountBelow_succ]
  cases b <;> cases x m <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_decide] at hb ⊢ <;> omega

#print axioms mod_lift


abbrev complement (x : Nat → Bool) : Nat → Bool := fun i => !x i

variable {m s k l : Nat}

/-- A simple cut in a noncritical computation yields a critical computation
    on one more input. This step uses no lower-bound assumption. -/
theorem Cut.critical (c : Cut streams (MOD 3 s m) complement k l)
    (hs : c.Simple) (hn : (m + s) % 3 ≠ 0) :
    ∃ r : Nat, (m + 1 + r) % 3 = 0 ∧ Computes streams (k + 1 + l + 1) (MOD 3 r (m + 1)) := by
  obtain ⟨hd, r, b, hr, hb⟩ := mod_lift hn
  have h := c.one_more hs hd (w := id) (fun _ hw => .of_mem hw) ((Free.input m).phase b)
  refine ⟨r, hr, ?_⟩
  rw [← funext hb]
  exact h

#print axioms Cut.critical

theorem Computes.lower {n r : Nat} (h : Computes streams k (MOD 3 r n))
    (hn : 4 ≤ n) (hprev : KnuthMenu.KLower (n - 1)) : 3 * n - 6 ≤ k := by
  obtain ⟨C, b, hw, hlen, he⟩ := h.compile
  obtain ⟨c, hw', hlen', he'⟩ := KnuthTiny.absorb (by omega) C b hw he
  exact Nat.le_trans (KnuthGeneral.size_ge_ih hn hprev c hw' he') (Nat.le_trans hlen' hlen)

#print axioms Computes.lower

/-- A noncritical circuit attaining the predicted size cannot have a
    simple cut. The lower bound is only assumed at its own length. -/
theorem Cut.mod_lower (c : Cut streams (MOD 3 s m) complement k l)
    (hs : c.Simple) (hn : (m + s) % 3 ≠ 0) (hm : 3 ≤ m) (hprev : KnuthMenu.KLower m) :
    3 * m - 4 ≤ k + 1 + l := by
  obtain ⟨r, _, hc⟩ := c.critical hs hn
  have := hc.lower (by omega) hprev
  omega

#print axioms Cut.mod_lower

/-- The noncritical restriction obtained by deleting two gates of
    a first counterexample may never expose the indicated cut. -/
theorem candidate_excludes_cut {n : Nat} {d : Circuit}
    (h : Candidate n d) (c : Cut streams (MOD 3 s (n - 1)) complement k l)
    (hn : (n - 1 + s) % 3 ≠ 0) (size : k + 1 + l + 2 ≤ d.length) : ¬ c.Simple := by
  intro hs
  have hl := h.length_ge
  have := c.mod_lower hs hn (by omega) (h.previous _ (by omega) (by omega))
  have := h.size
  omega

#print axioms candidate_excludes_cut

end KnuthConjecture.Lift
