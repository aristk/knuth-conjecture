import KnuthConjecture.Circuits
import KnuthConjecture.Small.KnuthTiny

/-! # Exact gate counts for the finite-input model -/

set_option autoImplicit false

namespace KnuthConjecture

/-- A lower bound and a matching circuit, both with exactly n available inputs. -/
structure Minimum (n r k : Nat) : Prop where
  lower : ∀ (C : B2Circuit) (b : Bool), Realizes n r C b → k ≤ C.gates.length
  attained : ∃ (C : B2Circuit) (b : Bool), Realizes n r C b ∧ C.gates.length = k

/-- The extension from n inputs to a stream does not change the optimum. -/
theorem minimum_iff {n r k : Nat} : Minimum n r k ↔ KnuthTiny.Exact n r k := by
  constructor
  · intro hm
    obtain ⟨C, b, hc, he⟩ := hm.attained
    refine ⟨?_, C, b, hc.wf, he, hc.on_stream⟩
    intro D d hw hd
    obtain ⟨E, hE, hlen⟩ := realizes_of_stream hw hd
    rw [← hlen]
    exact hm.lower E d hE
  · intro hm
    obtain ⟨C, b, hw, he, hc⟩ := hm.2
    obtain ⟨D, hD, hlen⟩ := realizes_of_stream hw hc
    exact ⟨fun E e hE => hm.1 E e hE.wf hE.on_stream, D, b, hD, hlen.trans he⟩

#print axioms minimum_iff

/-- Minimum number of binary gates with an arbitrary output phase. -/
noncomputable def complexity (n r : Nat) : Nat := KnuthTiny.LFree n r

theorem complexity_spec (n r : Nat) : Minimum n r (complexity n r) :=
  minimum_iff.mpr (KnuthTiny.LFree_spec n r)

#print axioms complexity_spec

theorem complexity_eq_iff {n r k : Nat} : complexity n r = k ↔ Minimum n r k :=
  ⟨fun h => h ▸ complexity_spec n r,
    fun h => (KnuthTiny.LFree_spec n r).unique (minimum_iff.mp h)⟩

#print axioms complexity_eq_iff

theorem complexity_eq_L {n : Nat} (hn : 2 ≤ n) (r : Nat) :
    complexity n r = L n r := by
  simpa [complexity, show ¬ n ≤ 1 by omega] using KnuthTiny.LFree_eq n r

#print axioms complexity_eq_L

theorem complexity_residue {n r s : Nat} (h : r % 3 = s % 3) :
    complexity n r = complexity n s := by
  have move {a b : Nat} (he : a % 3 = b % 3) : complexity n a ≤ complexity n b := by
    obtain ⟨C, d, hc, hl⟩ := (complexity_spec n b).attained
    rw [← hl]
    exact (complexity_spec n a).lower C d
      ⟨hc.wf, hc.inputs, fun x => (hc.computes x).trans (congrFun (residue he.symm) x)⟩
  exact Nat.le_antisymm (move h) (move h.symm)

#print axioms complexity_residue

/-- Knuth's proposed value, extended to the three short lengths. -/
def predicted (n r : Nat) : Nat :=
  if n ≤ 1 then 0 else if n = 2 then 1
  else 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0)

theorem predicted_eq {n : Nat} (hn : 3 ≤ n) (r : Nat) : predicted n r = knuthK n r := by
  simp [predicted, knuthK, knuthDelta, show ¬ n ≤ 1 by omega, show n ≠ 2 by omega]

#print axioms predicted_eq

/-- A construction for every residue, with all input indices in range. -/
theorem construction (n r : Nat) :
    ∃ (C : B2Circuit) (b : Bool), Realizes n r C b ∧ C.gates.length = predicted n r := by
  have tiny {k : Nat} (h : KnuthTiny.Exact n r k) (he : k = predicted n r) :
      ∃ (C : B2Circuit) (b : Bool), Realizes n r C b ∧ C.gates.length = predicted n r :=
    (minimum_iff.mpr (he ▸ h)).attained
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | rfl | hn
  · exact tiny (KnuthTiny.exact_zero r) rfl
  · exact tiny (KnuthTiny.exact_one r) rfl
  · exact tiny (KnuthTiny.exact_two r) rfl
  obtain ⟨C, hw, hl, hc⟩ := KnuthUpper.upper_witness n r hn
  obtain ⟨D, hD, hd⟩ := realizes_of_stream (b := false) (n := n) (r := r)
    hw (by simpa using hc)
  exact ⟨D, false, hD, hd.trans (hl.trans (predicted_eq hn r).symm)⟩

#print axioms construction

theorem upper_bound (n r : Nat) : complexity n r ≤ predicted n r := by
  obtain ⟨C, b, hC, hl⟩ := construction n r
  rw [← hl]
  exact (complexity_spec n r).lower C b hC

#print axioms upper_bound

end KnuthConjecture
