import KnuthConjecture.Small.KnuthUpper
import KnuthConjecture.Small.L3Unembed

set_option autoImplicit false

/-!
# Small lengths and the free output phase

The model of `L` can read an uncomplemented input at no cost. In the
paper the output of a circuit may also be complemented for free.
For every target depending on at least two inputs, the phase can be
absorbed into the last gate of a prefix. At length one it matters.
-/

namespace KnuthTiny

open KnuthMenu KnuthUpper KnuthMenuLemmas

/-- In the full basis a constant or an input can be the output directly.
Any other function needs an output gate. -/
private theorem one_le {f : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x, f x ≠ b) (hnp : ∀ i : Nat, ∃ x, f x ≠ x i)
    (C : B2Circuit) (hwf : C.WF) (hc : ∀ x, C.output x = f x) :
    1 ≤ C.gates.length := by
  cases ho : C.out with
  | gate i =>
    have href := hwf.2
    rw [ho] at href
    exact Nat.lt_of_le_of_lt (Nat.zero_le i) href
  | inp i =>
    obtain ⟨x, hx⟩ := hnp i
    exact False.elim (hx (by rw [← hc, B2Circuit.output, ho, getWire]))
  | const b =>
    obtain ⟨x, hx⟩ := hnc b
    exact False.elim (hx (by rw [← hc, B2Circuit.output, ho, getWire]))

#print axioms one_le

private theorem mod_one (r : Nat) (x : Nat → Bool) :
    MOD 3 r 1 x = if r % 3 = 0 then !(x 0) else if r % 3 = 1 then x 0 else false := by
  unfold MOD
  rw [popcountBelow_succ_bn, show popcountBelow 0 x = 0 from rfl, Nat.zero_add]
  rcases mod3_cases r with h | h | h <;> cases x 0 <;> simp [bn, h]

#print axioms mod_one

/-- A symmetric binary gate reads an arbitrary function of Hamming weight. -/
private theorem tableEval_weight (w : Nat → Bool) (a b : Bool) :
    tableEval (w 0) (w 1) (w 1) (w 2) a b = w (bn a + bn b) := by
  cases a <;> cases b <;> rfl

#print axioms tableEval_weight

private theorem zero_witness (r : Nat) :
    ∃ C : B2Circuit, C.WF ∧ C.gates.length = 0 ∧ ∀ x, C.output x = MOD 3 r 0 x :=
  ⟨⟨[], .const (decide (0 = r % 3))⟩, ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩

#print axioms zero_witness

private theorem one_witness (r : Nat) :
    ∃ C : B2Circuit, C.WF ∧ C.gates.length = (if r % 3 = 0 then 1 else 0) ∧
      ∀ x, C.output x = MOD 3 r 1 x := by
  by_cases h : r % 3 = 0
  · refine ⟨⟨[gAndNot (.const true) (.inp 0)], .gate 0⟩,
      ⟨⟨trivial, trivial, trivial⟩, Nat.zero_lt_one⟩, by rw [ite_eq_left h]; rfl, fun x => ?_⟩
    rw [mod_one, ite_eq_left h]
    exact LSmallExact.tableEval_and_not true (x 0)
  · by_cases h' : r % 3 = 1
    · refine ⟨⟨[], .inp 0⟩, ⟨trivial, trivial⟩, by rw [ite_eq_right h]; rfl, fun x => ?_⟩
      rw [mod_one, ite_eq_right h, ite_eq_left h']
      rfl
    · refine ⟨⟨[], .const false⟩, ⟨trivial, trivial⟩, by rw [ite_eq_right h]; rfl, fun x => ?_⟩
      rw [mod_one, ite_eq_right h, ite_eq_right h']
      rfl

#print axioms one_witness

private theorem two_witness (r : Nat) :
    ∃ C : B2Circuit, C.WF ∧ C.gates.length = 1 ∧ ∀ x, C.output x = MOD 3 r 2 x := by
  let w (k : Nat) := decide (k % 3 = r % 3)
  refine ⟨⟨[⟨w 0, w 1, w 1, w 2, .inp 0, .inp 1⟩], .gate 0⟩,
    ⟨⟨trivial, trivial, trivial⟩, Nat.zero_lt_one⟩, rfl, fun x => ?_⟩
  rw [MOD, popcount_two]
  exact tableEval_weight w (x 0) (x 1)

#print axioms two_witness

theorem L_zero (r : Nat) : L 0 r = 0 :=
  L_eq_of_exact 0 r 0 ⟨fun _ _ _ => Nat.zero_le _, zero_witness r⟩

#print axioms L_zero

theorem L_one (r : Nat) : L 1 r = if r % 3 = 0 then 1 else 0 := by
  refine L_eq_of_exact 1 r _ ⟨?_, one_witness r⟩
  split
  · rename_i h
    exact one_le (f := MOD 3 r 1)
      (fun b => ⟨fun _ => b, by simp [mod_one, h]⟩)
      (fun _ => ⟨fun _ => false, by simp [mod_one, h]⟩)
  · exact fun _ _ _ => Nat.zero_le _

#print axioms L_one

theorem L_two (r : Nat) : L 2 r = 1 :=
  L_eq_of_exact 2 r 1 ⟨one_le (MOD3_not_const r 2 (Nat.le_refl _))
    (fun i => by simpa using MOD3_not_proj r 2 (Nat.le_refl _) i false), two_witness r⟩

#print axioms L_two

/-- Every instance in the definition of `L` is realizable. -/
theorem witness (n r : Nat) : ∃ C : B2Circuit, C.WF ∧ ∀ x, C.output x = MOD 3 r n x := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | rfl | hn
  · obtain ⟨C, hwf, _, hc⟩ := zero_witness r
    exact ⟨C, hwf, hc⟩
  · obtain ⟨C, hwf, _, hc⟩ := one_witness r
    exact ⟨C, hwf, hc⟩
  · obtain ⟨C, hwf, _, hc⟩ := two_witness r
    exact ⟨C, hwf, hc⟩
  · obtain ⟨C, hwf, _, hc⟩ := upper_witness n r hn
    exact ⟨C, hwf, hc⟩

#print axioms witness

/-- The minimum cost when the circuit can choose a final phase. -/
def Exact (n r k : Nat) : Prop :=
  (∀ (C : B2Circuit) (b : Bool), C.WF → (∀ x, xor (C.output x) b = MOD 3 r n x) →
    k ≤ C.gates.length) ∧
  (∃ (C : B2Circuit) (b : Bool), C.WF ∧ C.gates.length = k ∧
    ∀ x, xor (C.output x) b = MOD 3 r n x)

theorem Exact.unique {n r k l : Nat} (h : Exact n r k) (h' : Exact n r l) : k = l := by
  obtain ⟨C, b, hwf, hl, hc⟩ := h.2
  obtain ⟨D, d, hD, hd, he⟩ := h'.2
  have := h.1 D d hD he
  have := h'.1 C b hwf hc
  omega

#print axioms Exact.unique

open L4R3OutputBypass

/-- Absorb the output phase at the last gate of a suitable prefix. -/
theorem absorb {n r : Nat} (hn : 2 ≤ n) (C : B2Circuit) (b : Bool) (hwf : C.WF)
    (hc : ∀ x, xor (C.output x) b = MOD 3 r n x) :
    ∃ c : Circuit, WFFrom 0 c ∧ c.length ≤ C.gates.length ∧
      ∀ x, circuitOutput c x = MOD 3 r n x := by
  let f (x : Nat → Bool) := xor (MOD 3 r n x) b
  have hC : ∀ x, C.output x = f x := by
    intro x
    simp [f, ← hc x]
  have hnc : ∀ a, ∃ x, f x ≠ a := by
    intro a
    obtain ⟨x, hx⟩ := MOD3_not_const r n hn (xor a b)
    exact ⟨x, fun e => hx (by rw [← e]; simp [f])⟩
  have hnp : ∀ i, ∃ x, f x ≠ x i := by
    intro i
    obtain ⟨x, hx⟩ := MOD3_not_proj r n hn i b
    exact ⟨x, fun e => hx (by rw [← e]; simp [f])⟩
  obtain ⟨c, hw, hl, he⟩ := exists_wf_le_of_b2 C hwf hC hnc hnp
  have hpos : 0 < c.length := by
    apply Nat.pos_of_ne_zero
    intro e
    obtain ⟨x, hx⟩ := hnc false
    apply hx
    rw [← he x, List.eq_nil_of_length_eq_zero e]
    rfl
  cases b
  · exact ⟨c, hw, hl, fun x => by simpa [f] using he x⟩
  · refine ⟨flipLastGate c, WFFrom_flipLastGate 0 c hw,
      by rw [flipLastGate_length]; exact hl, fun x => ?_⟩
    rw [circuitOutput_flipLastGate c x hpos, he]
    simp [f]

#print axioms absorb

theorem exact_of_two_le {n : Nat} (hn : 2 ≤ n) (r : Nat) : Exact n r (L n r) := by
  obtain ⟨C, hw, hc⟩ := witness n r
  obtain ⟨hm, D, hd, he, hl⟩ := L_spec n r C hw hc
  refine ⟨?_, D, false, hd, hl, by simpa using he⟩
  intro E b hwf hcomp
  obtain ⟨c, hcw, hlen, hcf⟩ := absorb hn E b hwf hcomp
  have hpos : 0 < c.length := by
    apply Nat.pos_of_ne_zero
    intro e
    obtain ⟨x, hx⟩ := MOD3_not_const r n hn false
    exact hx (by rw [← hcf x, List.eq_nil_of_length_eq_zero e]; rfl)
  have := hm (unembed c) (unembed_wf c hpos hcw)
    (fun x => by rw [unembed_output c hpos]; exact hcf x)
  rw [unembed_length] at this
  omega

#print axioms exact_of_two_le

theorem exact_iff {n r k : Nat} (hn : 2 ≤ n) : Exact n r k ↔ L n r = k :=
  ⟨fun h => (exact_of_two_le hn r).unique h, fun h => h ▸ exact_of_two_le hn r⟩

#print axioms exact_iff

theorem exact_zero (r : Nat) : Exact 0 r 0 := by
  obtain ⟨C, hw, hl, hc⟩ := zero_witness r
  exact ⟨fun _ _ _ _ => Nat.zero_le _, C, false, hw, hl, by simpa using hc⟩

#print axioms exact_zero

theorem exact_one (r : Nat) : Exact 1 r 0 := by
  refine ⟨fun _ _ _ _ => Nat.zero_le _, ?_⟩
  by_cases h : r % 3 = 0
  · refine ⟨⟨[], .inp 0⟩, true, ⟨trivial, trivial⟩, rfl, fun x => ?_⟩
    simp [B2Circuit.output, getWire, mod_one, h]
  · obtain ⟨C, hw, hl, hc⟩ := one_witness r
    exact ⟨C, false, hw, by simpa [h] using hl, by simpa using hc⟩

#print axioms exact_one

theorem exact_two (r : Nat) : Exact 2 r 1 := (exact_iff (by omega)).2 (L_two r)

#print axioms exact_two

theorem exact_exists (n r : Nat) : ∃ k, Exact n r k := by
  rcases show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with rfl | rfl | h
  · exact ⟨_, exact_zero r⟩
  · exact ⟨_, exact_one r⟩
  · exact ⟨_, exact_of_two_le h r⟩

#print axioms exact_exists

/-- The size function of the paper, including zero and one input. -/
noncomputable def LFree (n r : Nat) : Nat := Classical.choose (exact_exists n r)

theorem LFree_spec (n r : Nat) : Exact n r (LFree n r) :=
  Classical.choose_spec (exact_exists n r)

#print axioms LFree_spec

theorem LFree_eq (n r : Nat) : LFree n r = if n ≤ 1 then 0 else L n r := by
  apply (LFree_spec n r).unique
  split
  · rename_i h
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · exact exact_zero r
    · exact exact_one r
  · exact exact_of_two_le (by omega) r

#print axioms LFree_eq

end KnuthTiny
