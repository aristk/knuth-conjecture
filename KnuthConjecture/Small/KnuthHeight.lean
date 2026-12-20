import KnuthConjecture.Small.KnuthMixedReaders

set_option autoImplicit false
namespace KnuthHeight
open KnuthMenu KnuthMenuLemmas KnuthMixedReaders L4GraphReducedMinimal L4ActualGraphCounts

def maxOf (l : List Nat) : Nat := l.foldr max 0

theorem le_maxOf : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ maxOf l
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
      simp only [maxOf, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxOf h) (Nat.le_max_right _ _)

theorem maxOf_mem : ∀ {l : List Nat}, l ≠ [] → maxOf l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp [maxOf]
  | a :: b :: l, _ => by
      have ih := maxOf_mem (l := b :: l) (by simp)
      show max a (maxOf (b :: l)) ∈ a :: b :: l
      rcases Nat.le_total a (maxOf (b :: l)) with h | h
      · rw [Nat.max_eq_right h]
        exact List.mem_cons_of_mem _ ih
      · rw [Nat.max_eq_left h]
        exact List.mem_cons_self

/-- Longest path to a gate without readers, computed with fuel. -/
def heightF : Nat → Circuit → Nat → Nat
  | 0, _, _ => 0
  | f + 1, c, p => maxOf ((gateReaders c p).map (fun t => heightF f c t + 1))

def height (c : Circuit) (p : Nat) : Nat := heightF c.length c p

theorem gt_of_mem_gateReaders {c : Circuit} (hwf : WFFrom 0 c) {p t : Nat}
    (h : t ∈ gateReaders c p) : p < t := by
  obtain ⟨ht, hr⟩ := mem_gateReaders h
  exact lt_of_reads_gate hwf ht hr

theorem gateReaders_nil_of_ge {c : Circuit} (hwf : WFFrom 0 c) {p : Nat} (hp : c.length ≤ p) :
    gateReaders c p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have := gt_of_mem_gateReaders hwf ht
  obtain ⟨htl, _⟩ := mem_gateReaders ht
  omega

theorem heightF_of_ge {c : Circuit} (hwf : WFFrom 0 c) {p : Nat} (hp : c.length ≤ p) :
    ∀ f, heightF f c p = 0
  | 0 => rfl
  | f + 1 => by simp [heightF, gateReaders_nil_of_ge hwf hp, maxOf]

/-- Enough fuel gives the same height. -/
theorem heightF_stable {c : Circuit} (hwf : WFFrom 0 c) :
    ∀ d p, c.length - p ≤ d → ∀ f g, c.length - p ≤ f → c.length - p ≤ g →
      heightF f c p = heightF g c p
  | 0, p, hd, f, g, _, _ => by
      rw [heightF_of_ge hwf (by omega), heightF_of_ge hwf (by omega)]
  | d + 1, p, hd, f, g, hf, hg => by
      by_cases hp : c.length ≤ p
      · rw [heightF_of_ge hwf hp, heightF_of_ge hwf hp]
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        simp only [heightF]
        congr 1
        apply List.map_congr_left
        intro t ht
        have hpt := gt_of_mem_gateReaders hwf ht
        rw [heightF_stable hwf d t (by omega) f' g' (by omega) (by omega)]

theorem height_eq_heightF {c : Circuit} (hwf : WFFrom 0 c) {p : Nat} (f : Nat)
    (hf : c.length - p ≤ f) : height c p = heightF f c p :=
  heightF_stable hwf _ p (Nat.le_refl _) _ _ (by omega) hf

/-- The recursion for `height`, in terms of `height` itself. -/
theorem height_eq {c : Circuit} (hwf : WFFrom 0 c) (hpos : 0 < c.length) (p : Nat) :
    height c p = maxOf ((gateReaders c p).map (fun t => height c t + 1)) := by
  obtain ⟨L, hL⟩ : ∃ L, c.length = L + 1 := ⟨c.length - 1, by omega⟩
  have h1 : height c p = heightF (L + 1) c p := by
    unfold height
    rw [hL]
  rw [h1]
  show maxOf ((gateReaders c p).map (fun t => heightF L c t + 1)) = _
  congr 1
  apply List.map_congr_left
  intro t ht
  have hpt := gt_of_mem_gateReaders hwf ht
  rw [height_eq_heightF hwf L (by omega)]

/-- **A reader is strictly lower.** -/
theorem height_reader {c : Circuit} (hwf : WFFrom 0 c) {p t : Nat}
    (h : t ∈ gateReaders c p) : height c t + 1 ≤ height c p := by
  obtain ⟨htl, _⟩ := mem_gateReaders h
  rw [height_eq hwf (by omega) p]
  exact le_maxOf (List.mem_map_of_mem h)

theorem gateReaders_eq_single {c : Circuit} {p t : Nat} (hdeg : gateOutDeg c p = 1)
    (h : t ∈ gateReaders c p) : gateReaders c p = [t] := by
  rw [← gateReaders_length] at hdeg
  generalize gateReaders c p = l at hdeg h
  match l, hdeg, h with
  | [a], _, h => rw [List.mem_singleton.mp h]

/-- **A unique reader is exactly one lower.** -/
theorem height_unique_reader {c : Circuit} (hwf : WFFrom 0 c) {p t : Nat}
    (hdeg : gateOutDeg c p = 1) (h : t ∈ gateReaders c p) :
    height c p = height c t + 1 := by
  obtain ⟨htl, _⟩ := mem_gateReaders h
  rw [height_eq hwf (by omega) p, gateReaders_eq_single hdeg h]
  simp [maxOf]

theorem exists_max_height {c : Circuit} (hpos : 0 < c.length) :
    ∃ G, G < c.length ∧ ∀ q, q < c.length → height c q ≤ height c G := by
  have hne : (List.range c.length).map (height c) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_map, List.length_range, List.length_nil] at this
    omega
  obtain ⟨G, hG, hGe⟩ := List.mem_map.mp (maxOf_mem hne)
  refine ⟨G, List.mem_range.mp hG, fun q hq => ?_⟩
  rw [hGe]
  exact le_maxOf (List.mem_map_of_mem (List.mem_range.mpr hq))

/-- **A gate of maximal height reads no gate.** -/
theorem max_height_reads_no_gate {c : Circuit} (hwf : WFFrom 0 c) {G : Nat}
    (hG : G < c.length) (hmax : ∀ q, q < c.length → height c q ≤ height c G) (k : Nat)
    (hread : (c.get ⟨G, hG⟩).lhs = .gate k ∨ (c.get ⟨G, hG⟩).rhs = .gate k) : False := by
  have hkG : k < G := lt_of_reads_gate hwf hG hread
  have hmem : G ∈ gateReaders c k := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hG, ?_⟩
    rw [getD_eq_get_of_lt c G hG]
    simpa only [refsGateB, Bool.or_eq_true, beq_iff_eq] using hread
  have h1 := height_reader hwf hmem
  have h2 := hmax k (by omega)
  omega

def IsXorAt (c : Circuit) (q : Nat) : Prop := ∃ s, (c.getD q GATE_DEFAULT).fn = .xorLike s

/-- **The farthest gate**, preferring XOR on ties. -/
theorem exists_farthest {c : Circuit} (hpos : 0 < c.length) :
    ∃ G, G < c.length ∧ (∀ q, q < c.length → height c q ≤ height c G) ∧
      ∀ q, q < c.length → height c q = height c G → IsXorAt c q → IsXorAt c G := by
  obtain ⟨G0, hG0, hmax0⟩ := exists_max_height hpos
  by_cases hx : ∃ q, q < c.length ∧ height c q = height c G0 ∧ IsXorAt c q
  · obtain ⟨q, hq, hqe, hqx⟩ := hx
    exact ⟨q, hq, fun p hp => by rw [hqe]; exact hmax0 p hp, fun _ _ _ _ => hqx⟩
  · refine ⟨G0, hG0, hmax0, fun q hq hqe hqx => absurd ⟨q, hq, hqe, hqx⟩ hx⟩

/-- **Sibling of the farthest gate.** If the farthest gate `G` has a unique
reader `T`, any other gate operand `H` of `T` has the same height, reads no
gate, and is XOR only if `G` is. -/
theorem farthest_sibling {c : Circuit} (hwf : WFFrom 0 c) {G T H : Nat}
    (hmax : ∀ q, q < c.length → height c q ≤ height c G)
    (hpref : ∀ q, q < c.length → height c q = height c G → IsXorAt c q → IsXorAt c G)
    (hdeg : gateOutDeg c G = 1) (hT : T ∈ gateReaders c G) (hHT : T ∈ gateReaders c H)
    (hH : H < c.length) :
    height c H = height c G ∧
      (∀ k, ¬ ((c.get ⟨H, hH⟩).lhs = .gate k ∨ (c.get ⟨H, hH⟩).rhs = .gate k)) ∧
      (IsXorAt c H → IsXorAt c G) := by
  have h1 := height_unique_reader hwf hdeg hT
  have h2 := height_reader hwf hHT
  have h3 := hmax H hH
  have heq : height c H = height c G := by omega
  refine ⟨heq, fun k hk => ?_, hpref H hH heq⟩
  exact max_height_reads_no_gate hwf hH (fun q hq => by rw [heq]; exact hmax q hq) k hk

end KnuthHeight
