import KnuthConjecture.Charts.Size23by9B2
import KnuthConjecture.BooleanFunctions

/-!
# Circuits over the full binary basis

A gate carries any four truth values and two source wires. A wire denotes
a constant, an input, or an earlier gate. The designated output can be
complemented at no cost. The size is the number of gates.
-/

set_option autoImplicit false

namespace KnuthConjecture

def inRange (n : Nat) : Wire → Prop
  | .inp i => i < n
  | _ => True

/-- Every input occurrence, including the designated output, is below n. -/
def OnInputs (n : Nat) (C : B2Circuit) : Prop :=
  inRange n C.out ∧ ∀ g ∈ C.gates, inRange n g.lhs ∧ inRange n g.rhs

private def clampGate (n : Nat) (g : B2Gate) : B2Gate :=
  { g with lhs := clampInputWire n g.lhs, rhs := clampInputWire n g.rhs }

private theorem clamp_wire (n off : Nat) (w : Wire) :
    inRange n (clampInputWire n w) ∧ (wireRefOk off w → wireRefOk off (clampInputWire n w)) := by
  cases w with
  | inp i => by_cases h : i < n <;> simp [clampInputWire, inRange, wireRefOk, h]
  | gate _ | const _ => exact ⟨trivial, id⟩

#print axioms clamp_wire

private theorem clamp_wf (n off : Nat) (gs : List B2Gate) (h : B2WFFrom off gs) :
    B2WFFrom off (gs.map (clampGate n)) := by
  induction gs generalizing off with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨(clamp_wire n off g.lhs).2 h.1, (clamp_wire n off g.rhs).2 h.2.1,
      ih (off + 1) h.2.2⟩

#print axioms clamp_wf

private theorem clamp_output (n : Nat) (C : B2Circuit) (x : Nat → Bool) :
    getWire x (runB2Aux x [] (C.gates.map (clampGate n))) (clampInputWire n C.out) =
      C.output (clampEnv n x) := by
  have hr (gs : List B2Gate) (prior : List Bool) :
      runB2Aux x prior (gs.map (clampGate n)) = runB2Aux (clampEnv n x) prior gs := by
    induction gs generalizing prior with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, runB2Aux, clampGate, getWire_clampInputWire]
      exact congrArg _ (ih _)
  rw [getWire_clampInputWire, hr]
  rfl

#print axioms clamp_output

/-- Fix out-of-range inputs to false, without moving or deleting any gate. -/
theorem restrict_b2 (n : Nat) (C : B2Circuit) (h : C.WF) :
    ∃ D : B2Circuit, D.WF ∧ OnInputs n D ∧ D.gates.length = C.gates.length ∧
      ∀ x, D.output x = C.output (fun i => if i < n then x i else false) := by
  refine ⟨⟨C.gates.map (clampGate n), clampInputWire n C.out⟩,
    ⟨clamp_wf n 0 _ h.1, ?_⟩, ⟨(clamp_wire n 0 _).1, ?_⟩, by simp, clamp_output n C⟩
  · change wireRefOk (C.gates.map (clampGate n)).length (clampInputWire n C.out)
    rw [List.length_map]
    exact (clamp_wire n _ _).2 h.2
  intro g hg
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨(clamp_wire n 0 u.lhs).1, (clamp_wire n 0 u.rhs).1⟩

#print axioms restrict_b2

theorem OnInputs.congr {n : Nat} {C : B2Circuit} (h : OnInputs n C) {x y : Nat → Bool}
    (he : ∀ i, i < n → x i = y i) : C.output x = C.output y := by
  have hw (w : Wire) (hw : inRange n w) : clampInputWire n w = w := by
    cases w with
    | inp i => exact ite_eq_left (show i < n from hw)
    | gate _ | const _ => rfl
  have hg : C.gates.map (clampGate n) = C.gates := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro g hmem
    simp only [clampGate, hw g.lhs (h.2 g hmem).1, hw g.rhs (h.2 g hmem).2, id_eq]
  have eq (z : Nat → Bool) : C.output z = C.output (clampEnv n z) := by
    simpa only [hg, hw _ h.1, B2Circuit.output] using clamp_output n C z
  have hc : clampEnv n x = clampEnv n y := by
    funext i
    by_cases hi : i < n
    · simp [clampEnv, hi, he i hi]
    simp [clampEnv, hi]
  exact (eq x).trans ((congrArg C.output hc).trans (eq y).symm)

#print axioms OnInputs.congr

/-- A legal circuit on n input wires with the indicated output phase. -/
structure Realizes (n r : Nat) (C : B2Circuit) (phase : Bool) : Prop where
  wf : C.WF
  inputs : OnInputs n C
  computes : ∀ x : Bits n, xor (C.output (extend x)) phase = mod3 n r x

variable {n r : Nat} {C : B2Circuit} {b : Bool}

theorem Realizes.on_stream (h : Realizes n r C b) (x : Nat → Bool) :
    xor (C.output x) b = MOD 3 r n x := by
  have eq : C.output x = C.output (extend (first n x)) :=
    h.inputs.congr (fun i hi => by rw [extend_first, ite_eq_left hi])
  rw [eq, h.computes, mod3_first]

#print axioms Realizes.on_stream

/-- Inputs with indices at least n can be replaced by constants for free. -/
theorem realizes_of_stream (hw : C.WF) (hc : ∀ x, xor (C.output x) b = MOD 3 r n x) :
    ∃ D : B2Circuit, Realizes n r D b ∧ D.gates.length = C.gates.length := by
  obtain ⟨D, hw', hi, he, hd⟩ := restrict_b2 n C hw
  refine ⟨D, ⟨hw', hi, fun x => ?_⟩, he⟩
  have eq : (fun i => if i < n then extend x i else false) = extend x := by
    funext i
    by_cases h : i < n <;> simp [extend, h]
  rw [hd, eq, hc, mod3_extend]

#print axioms realizes_of_stream

end KnuthConjecture
