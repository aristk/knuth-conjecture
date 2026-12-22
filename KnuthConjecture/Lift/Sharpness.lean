import KnuthConjecture.Lift.Mod

set_option autoImplicit false

namespace KnuthConjecture.Lift

/-! ## The nonlinear exception really can cost two extra gates -/

theorem nonaffine_is_and {B : Bool → Bool → Bool} (h : ¬ Affine B) :
    ∃ a b c, ∀ u v, B u v = xor (xor u a && xor v b) c := by
  let z := B false false
  let p := B false true
  let q := B true false
  let r := B true true
  have he (u v : Bool) := evalGate_tableFn z p q r u v
  have ht (u v : Bool) : tableEval z p q r u v = B u v := by
    cases u <;> cases v <;> rfl
  by_cases ho : xor (xor z p) (xor q r) = true
  · refine ⟨xor z p, xor z q, xor z (xor z q && xor z p), fun u v => ?_⟩
    simpa only [tableFn, tableUsesLhs, tableUsesRhs, ho, Bool.true_or, Bool.true_and,
      ↓reduceIte, evalGate, ht] using (he u v).symm
  exfalso
  apply h
  refine ⟨tableUsesLhs z p q r, tableUsesRhs z p q r, z, fun u v => ?_⟩
  simpa only [tableFn, ite_eq_right ho, evalGate, ht] using (he u v).symm

#print axioms nonaffine_is_and

def both (x : Nat → Bool) : Bool := x 0 && x 1

theorem exceptional_cut {B : Bool → Bool → Bool} (h : ¬ Affine B) :
    ∃ c : Cut streams both complement 0 0, c.table = B ∧ ¬ c.Simple := by
  obtain ⟨a, b, d, he⟩ := nonaffine_is_and h
  let c : Cut streams both complement 0 0 := {
    wires := streams
    u := fun x => xor (x 0) a
    v := fun x => xor (x 1) b
    table := B
    suffix := fun x => xor x.2 d
    p := true
    q := true
    e := false
    before := .stop (fun _ hw => .of_mem hw)
    left := (Free.input 0).phase a
    right := (Free.input 1).phase b
    after := ((Free.of_mem (A := plug streams) (u := Prod.snd) (Or.inl rfl)).phase d).computes
    run := fun x => by simp [he, both]
    flipLeft := fun x => by simp [complement]
    flipRight := fun x => by simp [complement]
    flipSuffix := fun _ _ => by simp
  }
  exact ⟨c, rfl, by simp [Cut.Simple, c, h]⟩

#print axioms exceptional_cut

theorem both_disjoint (x : Nat → Bool) : ¬ (both x = true ∧ both (complement x) = true) := by
  simp [both, complement]
  grind

#print axioms both_disjoint

theorem both_select :
    select both complement id (fun x => xor (x 2) true) = MOD 3 0 3 := by
  funext x
  unfold select both complement MOD
  rw [popcountBelow_succ, popcountBelow_succ, popcountBelow_succ]
  simp only [id_eq, show popcountBelow 0 x = 0 by rfl]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

#print axioms both_select

/-- For every nonlinear table there is a one-gate cut whose selected
    function has exact complexity three. A phase of the selector turns
    the target into equality of three bits, already known to cost three. -/
theorem exception_tight {B : Bool → Bool → Bool} (h : ¬ Affine B) :
    (∃ c : Cut streams both complement 0 0, c.table = B ∧ ¬ c.Simple) ∧
    ∀ k, Computes streams k (select both complement id (fun x => xor (x 2) true)) ↔ 3 ≤ k := by
  refine ⟨exceptional_cut h, fun k => ⟨?_, ?_⟩⟩
  · rw [both_select]
    intro hc
    obtain ⟨C, b, hw, hl, he⟩ := hc.compile
    obtain ⟨D, hd, heq⟩ := realizes_of_stream hw he
    have := (complexity_spec 3 0).lower D b hd
    rw [exact_small (by omega)] at this
    change 3 ≤ D.gates.length at this
    omega
  intro hk
  obtain ⟨c, _, _⟩ := exceptional_cut h
  exact (c.two_more both_disjoint (w := id) (fun _ hw => .of_mem hw)
    ((Free.input 2).phase true)).increase hk

#print axioms exception_tight

end KnuthConjecture.Lift
