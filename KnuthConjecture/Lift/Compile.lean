import KnuthConjecture.Lift.Build

set_option autoImplicit false

namespace KnuthConjecture.Lift

variable {A B : Pool (Nat → Bool)} {s : Signal (Nat → Bool)} {off k : Nat}
  {prior : (Nat → Bool) → List Bool}

/-- Each signal already in the pool has a wire in the current prefix. -/
private def compilePool (A : Pool (Nat → Bool)) (off : Nat)
    (prior : (Nat → Bool) → List Bool) : Prop :=
  ∀ u, A u → ∃ w, wireRefOk off w ∧ ∀ x, getWire x (prior x) w = u x

private theorem compileFree (hp : compilePool A off prior) (h : Free A s) :
    ∃ w b, wireRefOk off w ∧ ∀ x, xor (getWire x (prior x) w) b = s x := by
  rcases h with ⟨c, hc⟩ | ⟨u, hu, b, hb⟩
  · exact ⟨.const c, false, trivial, fun x => by simp [getWire, hc x]⟩
  obtain ⟨w, hw, he⟩ := hp u hu
  exact ⟨w, b, hw, fun x => by rw [he x, hb x]⟩

#print axioms compileFree

private theorem compileAdjoin (hp : compilePool A off prior)
    (hl : ∀ x, (prior x).length = off) (u : Signal (Nat → Bool)) :
    compilePool (adjoin A u) (off + 1) (fun x => prior x ++ [u x]) := by
  intro v hv
  rcases hv with rfl | hv
  · refine ⟨.gate off, Nat.lt_succ_self _, fun x => ?_⟩
    rw [getWire, ← hl x, getD_append_eq]
  obtain ⟨w, hw, he⟩ := hp v hv
  cases w with
  | inp i => exact ⟨.inp i, trivial, he⟩
  | const b => exact ⟨.const b, trivial, he⟩
  | gate i =>
    change i < off at hw
    refine ⟨.gate i, Nat.lt_succ_of_lt hw, fun x => ?_⟩
    rw [getWire, getD_append_lt _ _ _ i (by rw [hl x]; exact hw)]
    exact he x

#print axioms compileAdjoin

private theorem compileTable (f : Bool → Bool → Bool) (x y : Bool) :
    tableEval (f false false) (f false true) (f true false) (f true true) x y = f x y := by
  cases x <;> cases y <;> rfl

#print axioms compileTable

/-- Starting with an existing prefix, emit a well-formed suffix for
    a requested output. Input phases are absorbed into each new table. -/
private theorem compileFrom (h : Builds A k B) (hs : B s)
    (hp : compilePool A off prior) (hl : ∀ x, (prior x).length = off) :
    ∃ (gs : List B2Gate) (w : Wire) (b : Bool),
      B2WFFrom off gs ∧ gs.length ≤ k ∧ wireRefOk (off + gs.length) w ∧
      ∀ x, xor (getWire x (prior x ++ runB2Aux x (prior x) gs) w) b = s x := by
  induction h generalizing off prior with
  | stop done =>
    obtain ⟨w, b, hw, he⟩ := compileFree hp (done s hs)
    exact ⟨[], w, b, trivial, Nat.zero_le _, hw, fun x => by simpa [runB2Aux] using he x⟩
  | @step A B k u v f left right tail ih =>
    obtain ⟨l, p, hlw, el⟩ := compileFree hp left
    obtain ⟨r, q, hrw, er⟩ := compileFree hp right
    let F := fun x y => f (xor x p) (xor y q)
    let g : B2Gate := ⟨F false false, F false true, F true false, F true true, l, r⟩
    have hg (x) : tableEval g.t00 g.t01 g.t10 g.t11 (getWire x (prior x) g.lhs)
        (getWire x (prior x) g.rhs) = f (u x) (v x) := by
      refine (compileTable F (getWire x (prior x) l) (getWire x (prior x) r)).trans ?_
      simp only [F, el x, er x]
    obtain ⟨gs, w, b, hwf, hlen, hw, he⟩ :=
      ih hs (compileAdjoin hp hl (fun x => f (u x) (v x))) (fun x => by simp [hl x])
    refine ⟨g :: gs, w, b, ⟨hlw, hrw, hwf⟩, Nat.succ_le_succ hlen, ?_, ?_⟩
    · rwa [List.length_cons, show off + (gs.length + 1) = off + 1 + gs.length by omega]
    intro x
    simpa only [runB2Aux, hg x, List.append_assoc, List.cons_append, List.nil_append] using he x

#print axioms compileFrom

theorem Computes.compile {k : Nat} {s : Signal (Nat → Bool)} (h : Computes streams k s) :
    ∃ (C : B2Circuit) (b : Bool), C.WF ∧ C.gates.length ≤ k ∧ ∀ x, xor (C.output x) b = s x := by
  have hp : compilePool streams 0 (fun _ => []) := by
    rintro u ⟨i, rfl⟩
    exact ⟨.inp i, trivial, fun _ => rfl⟩
  obtain ⟨gs, w, b, hwf, hlen, hw, he⟩ :=
    compileFrom h (s := s) rfl hp (fun _ => rfl)
  exact ⟨⟨gs, w⟩, b, ⟨hwf, by simpa using hw⟩, hlen, he⟩

#print axioms Computes.compile

end KnuthConjecture.Lift
