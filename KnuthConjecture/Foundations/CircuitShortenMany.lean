import KnuthConjecture.Small.L4R4TwoInputBranchingXor

set_option autoImplicit false
namespace CircuitShortenMany
open L4R4TwoInputBranchingXor
open L4R3OutputBypass
open L4OutputBypassCounts
open L4OutputBypassLong

/-- A duplicate-free list of naturals in `(lo, hi]` has at most `hi - lo`
elements. -/
theorem nodup_length_le_of_bounds :
    ∀ (hi lo : Nat) (l : List Nat), l.Nodup →
      (∀ q ∈ l, lo < q ∧ q ≤ hi) → l.length ≤ hi - lo := by
  intro hi
  induction hi with
  | zero =>
      intro lo l _ hb
      cases l with
      | nil => simp
      | cons a t =>
          have := hb a List.mem_cons_self
          omega
  | succ hi ih =>
      intro lo l hnd hb
      by_cases hm : hi + 1 ∈ l
      · have hlo : lo < hi + 1 := (hb _ hm).1
        have hlen := List.length_erase_of_mem hm
        have hsub := ih lo (l.erase (hi + 1)) (List.Nodup.erase _ hnd) (by
          intro q hq
          have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
          have := hb q hq'.2
          omega)
        have hpos : 0 < l.length := List.length_pos_of_mem hm
        omega
      · have hsub := ih lo l hnd (by
          intro q hq
          have := hb q hq
          have hne : q ≠ hi + 1 := fun h => hm (h ▸ hq)
          omega)
        omega

/-- A list splits along a predicate. -/
theorem length_le_filter_add (p : Nat → Bool) :
    ∀ l : List Nat,
      l.length ≤ (l.filter p).length + (l.filter (fun q => !p q)).length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hp : p a <;> simp [hp] <;> omega

/-- **Removing any duplicate-free set of degenerate positions.** -/
theorem shorten_many
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s) :
    ∀ (B : Nat) (c : Circuit) (S : List Nat),
      WFFrom 0 c →
      (∀ x : Nat → Bool, circuitOutput c x = F x) →
      S.Nodup →
      (∀ q ∈ S, q < B ∧ q < c.length ∧ DegenAllX c q) →
      ∃ d : Circuit,
        WFFrom 0 d ∧
        (∀ x : Nat → Bool, circuitOutput d x = F x) ∧
        d.length + S.length ≤ c.length := by
  intro B
  induction B with
  | zero =>
      intro c S hwf hcomp _ hS
      cases S with
      | nil => exact ⟨c, hwf, hcomp, by simp⟩
      | cons a t =>
          have := (hS a List.mem_cons_self).1
          omega
  | succ B ih =>
      intro c S hwf hcomp hnd hS
      by_cases hB : B ∈ S
      · obtain ⟨_, hBc, hdeg⟩ := hS B hB
        by_cases hint : B + 1 < c.length
        · obtain ⟨c', hwf', hcomp', hlen', htr⟩ :=
            internal_eliminate hwf hcomp hBc hint hdeg
          obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
            ih c' (S.erase B) hwf' hcomp' (List.Nodup.erase _ hnd) (by
              intro q hq
              have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
              obtain ⟨hqB, _, hqdeg⟩ := hS q hq'.2
              have hlt : q < B := by omega
              exact ⟨hlt, by omega, htr q hlt hqdeg⟩)
          have hlenE := List.length_erase_of_mem hB
          have hpos : 0 < S.length := List.length_pos_of_mem hB
          exact ⟨d, hwfD, hcompD, by omega⟩
        · have hlast : B + 1 = c.length := by omega
          obtain ⟨k, s, hkB, hcompT⟩ :=
            last_degenerate_bypass hnc hnp hcomp hlast hdeg
          have hkC : k < c.length := by omega
          have hlenT : (truncBiasGate c k s).length = k + 1 :=
            truncBiasGate_length c hkC s
          have hwfT := WFFrom_truncBiasGate c hwf k s
          let p : Nat → Bool := fun q => decide (q ≤ k)
          obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
            ih (truncBiasGate c k s) (S.filter p) hwfT hcompT
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
                have hqk : q ≤ k := of_decide_eq_true hqp
                obtain ⟨_, _, hqdeg⟩ := hS q hqS
                exact ⟨by omega, by omega,
                  degen_truncBiasGate_le s hkC hqk hqdeg⟩)
          have hhigh :=
            nodup_length_le_of_bounds B k (S.filter (fun q => !p q))
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
                have hqk : ¬ q ≤ k := by
                  intro h
                  simp [p, h] at hqp
                have := (hS q hqS).1
                omega)
          have hsplit := length_le_filter_add p S
          exact ⟨d, hwfD, hcompD, by omega⟩
      · exact ih c S hwf hcomp hnd (by
          intro q hq
          obtain ⟨hqB, hqc, hqdeg⟩ := hS q hq
          have hne : q ≠ B := fun h => hB (h ▸ hq)
          exact ⟨by omega, hqc, hqdeg⟩)

end CircuitShortenMany
