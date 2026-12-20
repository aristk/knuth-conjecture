import KnuthConjecture.Network.GateMasks
import KnuthConjecture.Network.LoneOperand

set_option autoImplicit false

/-! # The number of gates receiving a primary input

If no AND takes two primaries, each gate receives at most one
linear form from primary wires. At high index these forms must
span the chart as soon as one of them is a single coordinate.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {X : List Nat} {G : Program} {o : Nat} {g : Box} {σ : State145}
  {n : Net} {a : Nat → Nat}

def touches (X : List Nat) (g : Box) : Bool := X.contains g.a || X.contains g.b

theorem touches_iff : touches X g = true ↔ g.a ∈ X ∨ g.b ∈ X := by simp [touches]

def branches (G : Program) (o : Nat) : List Nat :=
  (ids G).filter (fun i => decide (2 ≤ (refs G o).count i))

/-- Every primary AND operand is paired with a branching gate. -/
def Partner (X : List Nat) (G : Program) (o : Nat) : Prop :=
  ∀ g ∈ G, g.conj = true → (g.a ∈ X → g.b ∈ branches G o) ∧
    (g.b ∈ X → g.a ∈ branches G o)

theorem Violation.partner (h : Violation σ n a) (hy : n.Y = []) : Partner n.X n.G n.o := by
  intro g hg hc
  constructor
  · intro hm
    obtain ⟨hl, hh⟩ := h.and_partner hy hg hc hm (.inl ⟨rfl, rfl⟩)
    exact List.mem_filter.mpr ⟨hl, decide_eq_true hh⟩
  intro hm
  obtain ⟨hl, hh⟩ := h.and_partner hy hg hc hm (.inr ⟨rfl, rfl⟩)
  exact List.mem_filter.mpr ⟨hl, decide_eq_true hh⟩

private def primaryPart (X : List Nat) (a : Nat → Nat) (i : Nat) : Sig :=
  if i ∈ X then coord (a i) else fun _ => false

private def contribution (X : List Nat) (a : Nat → Nat) (g : Box) : Sig :=
  fun z => xor (primaryPart X a g.a z) (primaryPart X a g.b z)

private theorem Reads.contributions (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hy : n.Y = []) (hp : Partner n.X n.G n.o) (ho : n.o ∉ n.X) :
    Controls σ ((n.G.filter (touches n.X)).map (contribution n.X a)) := by
  have linear (i) : BoolLinearForm (primaryPart n.X a i) := by
    unfold primaryPart
    split
    · exact coordinateEvaluation_boolLinear _
    exact ⟨rfl, fun _ _ => rfl⟩
  constructor
  · intro s hs
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hs
    exact linear_xor (linear _) (linear _)
  intro z hz hf x hx
  let w i := primaryPart n.X a i z
  have out (i) (hi : i ∉ n.X) : w i = false := by simp [w, primaryPart, hi]
  have sep (i) (hi : i ∈ ids n.G) : i ∉ n.X :=
    fun he => hr.chain.sep (List.mem_append_left _ he) hi
  apply bxor_false145
  apply Eq.trans _ (out _ ho)
  apply ha.output_diff hr hy hz hx w (fun i hi => by simp [w, primaryPart, hi, coord])
  intro g hg
  have he : xor (w g.a) (w g.b) = false := by
    by_cases hm : touches n.X g = true
    · exact hf _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, hm⟩, rfl⟩)
    rw [touches_iff, not_or] at hm
    rw [out _ hm.1, out _ hm.2]; rfl
  refine ⟨(out _ (sep _ (mem_ids.mpr ⟨g, hg, rfl⟩))).trans he.symm, fun hc => ?_⟩
  have hb : w g.b = false := by
    by_cases hm : g.a ∈ n.X
    · exact out _ (sep _ (List.mem_filter.mp ((hp _ hg hc).1 hm)).1)
    exact (bxor_false145 he).symm.trans (out _ hm)
  exact ⟨(bxor_false145 he).trans hb, hb⟩

theorem Reads.no_output (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hi : Inst37 σ) (hp : 4 < phi11 σ) : n.o ∉ n.X := by
  intro ho
  obtain ⟨hb, he⟩ := ha _ ho
  obtain ⟨b, hv⟩ := ((output (inst11_of_inst37 hi)).symm.trans (hr.result.trans he)).phase
  exact Int.not_le_of_gt hp (literal_bound_chart hi (real_of_mem hi hb) b
    (fun x hx => (hv x hx).trans (Bool.xor_comm _ _)))

private theorem double_count (h : ∀ g ∈ G, touches X g = true → g.a ∈ X ∧ g.b ∈ X) :
    2 * (G.filter (touches X)).length ≤ ((refs G o).filter X.contains).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have hh := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    by_cases he : touches X g = true
    · obtain ⟨ha, hb⟩ := h g List.mem_cons_self he
      simp only [refs, List.filter_cons, he, List.contains_iff_mem.mpr ha,
        List.contains_iff_mem.mpr hb, if_true, List.length_cons]
      omega
    have := mt touches_iff.mpr he
    rw [not_or] at this
    simp [refs, he, this.1, this.2, hh]

/-- At least f gates touch primaries, if there are fewer than 2(f−1)
    primary occurrences and all AND partners branch. -/
theorem Reads.touch_rank (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hi : Inst37 σ) (hq : 4 < phi11 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hy : n.Y = []) (hp : Partner n.X n.G n.o)
    (hd : ((refs n.G n.o).filter n.X.contains).length + 2 < 2 * σ.Fp.length) :
    σ.Fp.length ≤ (n.G.filter (touches n.X)).length := by
  let L := (n.G.filter (touches n.X)).map (contribution n.X a)
  have hc : Controls σ L := ha.contributions hr hy hp (ha.no_output hr hi hq)
  have hl : L.length = (n.G.filter (touches n.X)).length := List.length_map _
  rw [← hl]
  by_cases hm : ∃ i ∈ σ.Re, coord i ∈ L
  · exact hc.rank hi hk (.inr hm)
  have both (g) (hg : g ∈ n.G) (ht : touches n.X g = true) : g.a ∈ n.X ∧ g.b ∈ n.X := by
    have hv : contribution n.X a g ∈ L := List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, ht⟩, rfl⟩
    rcases touches_iff.mp ht with h | h
    · refine ⟨h, Classical.byContradiction fun e => hm ⟨_, real_of_mem hi (ha _ h).1, ?_⟩⟩
      rwa [show coord (a g.a) = contribution n.X a g by funext; simp [contribution, primaryPart, h, e]]
    refine ⟨Classical.byContradiction fun e => hm ⟨_, real_of_mem hi (ha _ h).1, ?_⟩, h⟩
    rwa [show coord (a g.b) = contribution n.X a g by funext; simp [contribution, primaryPart, h, e]]
  obtain ⟨i, hi'⟩ := List.exists_mem_of_length_pos (by omega : 0 < σ.Fp.length)
  have := hc.rank_succ hi hk (real_of_mem hi (hi.normal.pivotsSub i hi'))
  have := double_count (o := n.o) both
  omega

#print axioms Reads.touch_rank

end KnuthNet
