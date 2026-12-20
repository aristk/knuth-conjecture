import KnuthConjecture.Circuits

set_option autoImplicit false

namespace KnuthConjecture.Lift

/-!
A pool is the family of signals already available on wires. Costs count
binary tables. Constants, phases and repeated use of a wire are free.
-/

abbrev Signal (α : Type) := α → Bool

abbrev Pool (α : Type) := Signal α → Prop

variable {α β : Type}

def Free (A : Pool α) (s : Signal α) : Prop :=
  (∃ b, ∀ x, s x = b) ∨ ∃ u, A u ∧ ∃ b, ∀ x, s x = xor (u x) b

def adjoin (A : Pool α) (s : Signal α) : Pool α := fun v => v = s ∨ A v

def single (s : Signal α) : Pool α := fun v => v = s

def streams : Pool (Nat → Bool) := fun v => ∃ i, v = fun x => x i

/-- All signals of the last pool can be provided simultaneously within the budget. -/
inductive Builds : Pool α → Nat → Pool α → Prop
  | stop {A B : Pool α} {k : Nat}
      (done : ∀ s, B s → Free A s) : Builds A k B
  | step {A B : Pool α} {k : Nat} {u v : Signal α} (f : Bool → Bool → Bool)
      (left : Free A u) (right : Free A v)
      (tail : Builds (adjoin A (fun x => f (u x) (v x))) k B) : Builds A (k + 1) B

abbrev Computes (A : Pool α) (k : Nat) (s : Signal α) := Builds A k (single s)

variable {A B C : Pool α} {D E : Pool β} {u v : Signal α} {k l : Nat}

theorem Free.of_mem (h : A u) : Free A u :=
  Or.inr ⟨u, h, false, fun x => (Bool.xor_false (u x)).symm⟩

#print axioms Free.of_mem

theorem Free.const (b : Bool) : Free A (fun _ => b) := Or.inl ⟨b, fun _ => rfl⟩

#print axioms Free.const

theorem Free.latest : Free (adjoin A u) u := .of_mem (Or.inl rfl)

#print axioms Free.latest

theorem Free.keep (h : Free A u) : Free (adjoin A v) u := by
  rcases h with hc | ⟨w, hw, hp⟩
  · exact Or.inl hc
  exact Or.inr ⟨w, Or.inr hw, hp⟩

#print axioms Free.keep

theorem Free.phase (h : Free A u) (b : Bool) : Free A (fun x => xor (u x) b) := by
  rcases h with ⟨c, hc⟩ | ⟨w, hw, c, hc⟩
  · exact Or.inl ⟨xor c b, fun x => congrArg (fun y => xor y b) (hc x)⟩
  exact Or.inr ⟨w, hw, xor c b, fun x => by simp only [hc x, Bool.xor_assoc]⟩

#print axioms Free.phase

theorem Free.map (h : Free A u) (e : β → α) (ha : ∀ s, A s → Free D (s ∘ e)) :
    Free D (u ∘ e) := by
  rcases h with ⟨b, hb⟩ | ⟨w, hw, b, hb⟩
  · exact Or.inl ⟨b, fun x => hb (e x)⟩
  rw [show u ∘ e = fun x => xor ((w ∘ e) x) b from funext (fun x => hb (e x))]
  exact (ha w hw).phase b

#print axioms Free.map

theorem Free.mono (h : Free A u) (ha : ∀ s, A s → Free B s) : Free B u :=
  h.map id ha

#print axioms Free.mono

theorem Free.computes (h : Free A u) : Computes A k u :=
  .stop fun _ hv => (show _ = u from hv).symm ▸ h

#print axioms Free.computes

theorem Free.input (i : Nat) : Free streams (fun x => x i) :=
  .of_mem ⟨i, rfl⟩

#print axioms Free.input

theorem Builds.increase (h : Builds A k B) (hle : k ≤ l) : Builds A l B := by
  induction h generalizing l with
  | stop done => exact .stop done
  | step f left right _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .step f left right (ih (by omega))

#print axioms Builds.increase

/-- Run one block with inputs substituted by available wires and then use its
    results. The continuation retains all previous wires, including unused ones. -/
theorem Builds.bind (h : Builds A k B) (e : β → α) (ha : ∀ s, A s → Free D (s ∘ e))
    (next : ∀ P : Pool β, (∀ s, D s → Free P s) →
      (∀ s, B s → Free P (s ∘ e)) → Builds P l E) :
    Builds D (k + l) E := by
  induction h generalizing D with
  | stop done =>
    have hnext := next D (fun _ h => .of_mem h) (fun s hs => (done s hs).map e ha)
    exact hnext.increase (by omega)
  | @step A B k u v f left right tail ih =>
    rw [Nat.succ_add]
    refine .step f (left.map e ha) (right.map e ha) (ih ?_ ?_)
    · rintro w (rfl | hw)
      · exact Free.latest
      exact (ha _ hw).keep
    intro P hp hq
    exact next P (fun s hs => hp s (Or.inr hs)) hq

#print axioms Builds.bind

theorem Builds.chain (h : Builds A k B) (h' : Builds B l C) : Builds A (k + l) C := by
  refine h.bind id (fun _ hs => .of_mem hs) (fun P _ hp => ?_)
  rw [← Nat.add_zero l]
  exact h'.bind id hp (fun _ _ hq => .stop hq)

#print axioms Builds.chain

theorem Computes.feed (h : Computes A k u) (e : β → α) (ha : ∀ s, A s → Free D (s ∘ e)) :
    Computes D k (u ∘ e) := by
  rw [← Nat.add_zero k]
  exact h.bind e ha fun _ _ hp => (hp u rfl).computes

#print axioms Computes.feed

theorem Computes.finish (h : Computes A k u) (hv : Free A v) (f : Bool → Bool → Bool) :
    Computes A (k + 1) (fun x => f (u x) (v x)) := by
  refine h.bind id (fun _ hs => .of_mem hs) ?_
  intro P hp hq
  exact .step f (hq u rfl) (hv.mono hp) Free.latest.computes

#print axioms Computes.finish

theorem Free.binary (hu : Free A u) (hv : Free A v) (f : Bool → Bool → Bool) :
    Computes A 1 (fun x => f (u x) (v x)) :=
  .step f hu hv Free.latest.computes

#print axioms Free.binary

/-- All the old signals and one new independent Boolean input. -/
def plug (A : Pool α) : Pool (α × Bool) :=
  adjoin (fun v => ∃ u, A u ∧ v = u ∘ Prod.fst) Prod.snd

theorem plug_available {a : Signal β} (ha : Free D a) (e : β → α)
    (h : ∀ s, A s → Free D (s ∘ e)) :
    ∀ s, plug A s → Free D (s ∘ fun x => (e x, a x)) := by
  rintro s (rfl | ⟨u, hu, rfl⟩)
  · exact ha
  exact h u hu

#print axioms plug_available

end KnuthConjecture.Lift
