import KnuthConjecture.Network.Encoded
import KnuthConjecture.Network.Net
import KnuthConjecture.Small.KnuthEquality

set_option autoImplicit false

/-!
# Inclusion of ordinary circuits

Name every directly read input, translate the gates literally and
then clear the constant name. This requires no simplicity,
minimality or liveness assumption on the circuit.
-/

namespace KnuthNet

open KnuthMatrix
open ValidateWeightedGENormalization (referencesInput)

variable {D : Domain} {s : Sig} {X : List Nat} {c : Circuit}

theorem fresh_bound (X : List Nat) : ∃ m : Nat, ∀ i ∈ X, i < m := by
  induction X with
  | nil => exact ⟨0, by simp⟩
  | cons i X ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨i + m + 1, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    have := hm j hj
    omega

#print axioms fresh_bound

theorem plain {G : Program} {o : Nat} {v : Values} (hx : X.Nodup)
    (h : Chain X G o) (hs : Sound D v G) (ht : Same D s (wire v o)) :
    Runs D s ⟨X, [], [], G, o, v⟩ := by
  refine ⟨⟨?_, by simp, fun _ hi => (mem_ports.mp hi).2, Square.nil⟩,
    by simp [Holds], by simp, ?_, hs, ht⟩
  · simpa using hx
  · simpa [Net.U] using h

#print axioms plain

theorem of_circuit (hw : WF c) (hx : X.Nodup) (hi : ∀ i, referencesInput c i = true → i ∈ X)
    (hs : Same D s (circuitOutput c)) (ho : ¬ Fixed D s) :
    ∃ n : Net, Runs D s n ∧ n.X = X ∧ (∀ i ∈ X, n.port i = coord i) ∧
      n.gates ≤ c.length := by
  obtain ⟨m, hm⟩ := fresh_bound X
  have hc := encode_chain hm hw hi
  have he := encode_sound hw (fun i h => hm i (hi i h)) D
  have hz : Fixed D (wire (values m c) m) := ⟨false, fun x _ => values_const m c x⟩
  rw [← values_output m c] at hs
  obtain ⟨H, r, hH, hv, heq, hl⟩ := hc.drop_const he hz (fun h => ho (hs.fixed h))
  rw [encode_length] at hl
  exact ⟨_, plain hx hH hv (hs.trans heq), rfl, fun i h => values_lt (hm i h) c,
    by simpa [Net.gates] using hl⟩

#print axioms of_circuit

def Input (σ : State145) (s : Sig) : Prop := ∃ i ∈ σ.S, s = coord i

def target (σ : State145) : Sig := GMOD3 σ.sign σ.r σ.Re

theorem of_chart {σ : State145} (h : Inst11 σ) (ho : ¬Fixed σ.Dom (target σ)) :
    ∃ n : Net, Runs σ.Dom (target σ) n ∧ Sources σ.Dom (Input σ) n ∧
      n.price ≤ vWeight37 σ := by
  let X := σ.S.filter (referencesInput σ.c)
  have hx : X.Nodup := h.pre.Snodup.sublist List.filter_sublist
  have hr : ∀ i, referencesInput σ.c i = true → i ∈ X :=
    fun i hi => List.mem_filter.mpr ⟨h.pre.covers i hi, hi⟩
  have hs : Same σ.Dom (target σ) (circuitOutput σ.c) := by
    apply Same.of_eq
    intro x hdom
    exact (h.pre.output hdom).symm
  obtain ⟨n, hn, he, hv, hl⟩ := of_circuit h.pre.wf hx hr hs ho
  refine ⟨n, hn, ⟨?_⟩, ?_⟩
  · intro i hi
    rw [he] at hi
    exact ⟨coord i, ⟨i, (List.mem_filter.mp hi).1, rfl⟩, by rw [hv i hi]; exact Same.refl _ _⟩
  · rw [Net.price, he]
    exact Nat.add_le_add_right hl X.length

#print axioms of_chart

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P U : List Nat} {R : Rows} {G : Program} {o : Nat} {n : Net}
  {D : Domain} {s : Sig} {v : Values} {x y : Bits}

theorem Lin.agree (h : Lin X Y R P) (hv : Holds D v R) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ X, v x i = v y i) : ∀ i ∈ X ++ Y, v x i = v y i := by
  let z : Bits := fun i => if i ∈ Y then xor (v x i) (v y i) else false
  have hz : Supported Y z := fun i hm => ite_eq_right hm
  have he (i : Nat) (hm : i ∈ X ++ Y) : z i = xorDir (v x) (v y) i := by
    rcases List.mem_append.mp hm with hm | hm
    · simp [z, xorDir, hi i hm]
    exact ite_eq_left hm
  have hzero : ∀ i, z i = false := by
    apply h.square.det z hz
    intro r hr
    refine (par_congr ?_).trans (hv.diff hx hy hr)
    exact fun i hm => he i (h.rows i (List.mem_flatten.mpr ⟨r, hr, hm⟩))
  intro i hm
  exact bxor_false145 ((he i hm).symm.trans (hzero i))

#print axioms Lin.agree

theorem Same.agree {t : Sig} (h : Same D s t) (hx : D x) (hy : D y)
    (he : t x = t y) : s x = s y := by
  apply bxor_false145
  rw [h.diff hx hy, he, Bool.xor_self]

#print axioms Same.agree

theorem Chain.agree (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ U, v x i = v y i) : v x o = v y o := by
  induction G generalizing U with
  | nil => exact hi o h
  | cons g G ih =>
    apply ih h.2.2.2 hs.tail
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have ha : wire v g.a x = wire v g.a y := hi _ h.1
      have hb : wire v g.b x = wire v g.b y := hi _ h.2.1
      have hg := hs.head
      unfold Box.ok Op at hg
      split at hg
      · obtain ⟨_, _, hop⟩ := hg
        exact hop.agree hx hy (by rw [ha, hb])
      exact hg.agree hx hy (by rw [ha, hb])
    exact hi i hm

#print axioms Chain.agree

theorem Runs.agree (h : Runs D s n) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ n.X, n.v x i = n.v y i) : s x = s y :=
  h.result.agree hx hy (h.chain.agree h.sound hx hy (h.lin.agree h.holds hx hy hi))

#print axioms Runs.agree

theorem Runs.read (h : Runs D s n) (ho : ¬Fixed D s) : 1 ≤ n.X.length := by
  apply Nat.le_of_not_gt
  intro hl
  apply ho
  apply Fixed.of_eq
  intro x hx y hy
  apply h.agree hx hy
  intro i hi
  have := List.length_pos_of_mem hi
  omega

#print axioms Runs.read

end KnuthNet
