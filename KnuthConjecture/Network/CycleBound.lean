import KnuthConjecture.Network.Expose
import KnuthConjecture.Network.Joint

set_option autoImplicit false

/-! # The number of primary positions left in a cyclic system -/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop}
  {X Y P : List Nat} {R : Rows}

/-- A nonempty square system cannot have exactly two occurrences
    of every column. The sum of its equations would vanish. -/
theorem cycle_count (hs : Square Y R) (hy : Y ≠ [])
    (hm : ∀ i ∈ Y, 2 ≤ R.flatten.count i) :
    2 * R.length < (R.flatten.filter Y.contains).length := by
  rw [← count_over_subset hs.cols, excess_count _ _ 2 hm, hs.size]
  apply Nat.lt_add_of_pos_right
  apply Nat.pos_of_ne_zero
  intro he
  have hr : R ≠ [] := fun h => hy (List.eq_nil_of_length_eq_zero (by rw [← hs.size, h]; rfl))
  apply hr
  apply hs.no_zero_sum (J := []) (by simp)
  intro z hz
  have eq : (Y.filter z).contains = z := by
    funext j
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
    exact ⟨And.right, fun h => ⟨Classical.byContradiction
      (fun e => Bool.false_ne_true ((hz j e).symm.trans h)), h⟩⟩
  have val (j) (hj : j ∈ Y.filter z) : R.flatten.count j = 2 := by
    have := (List.mem_filter.mp hj).1
    exact Nat.le_antisymm (by simpa using excess_upper this (Nat.le_of_eq he)) (hm j this)
  rw [parityOver_filter145, ← eq, ← count_over_subset (hs.cols.filter z),
    List.map_congr_left val, show (fun _ : Nat => 2) = Function.const Nat 2 from rfl,
    List.map_const, List.sum_replicate_nat]
  simp

/-- At least four equations remain if no column can be exposed.
    They can use strictly fewer primary positions than their cost. -/
theorem cycle_size (h : Lin X Y R P) (hn : Normal Y R P) (hp : NoPair R)
    (hy : Y ≠ []) (hm : ∀ i ∈ Y, 2 ≤ R.flatten.count i) :
    4 ≤ R.length ∧ (places X R).length + 2 * R.length < R.flatten.length := by
  have hl := cycle_count h.square hy hm
  constructor
  · apply Nat.le_of_not_gt
    intro ht
    have hle (r) (hr : r ∈ R) : (r.filter Y.contains).length ≤ Function.const Row 2 r := by
      have := hp.row_bound h.square.rows hn.distinct hm hr
      rw [List.length_erase_of_mem hr] at this
      exact Nat.le_trans this (show R.length - 1 ≤ 2 by omega)
    have hu := sum_le_of_mem hle
    rw [List.map_const, List.sum_replicate_nat] at hu
    rw [List.filter_flatten, List.length_flatten, List.map_map] at hl
    exact (Nat.not_lt_of_ge (Nat.le_trans hu (Nat.le_of_eq (Nat.mul_comm _ _)))) hl
  have he := count_over_names h.names h.rows
  rw [List.map_append, List.sum_append, count_over_subset h.inputs,
    count_over_subset h.square.cols] at he
  rw [← he]
  exact Nat.add_lt_add_left hl _

#print axioms cycle_size

/-- Expose every column with one defining occurrence. -/
theorem Opt.peel {n : Net} (ho : Opt D s A n) (hb : Basic n) (ht : ¬Fixed D s) :
    ∃ m, Opt D s A m ∧ Basic m ∧ m.X = n.X ∧ m.price = n.price ∧
      (∀ i ∈ n.X, m.port i = n.port i) ∧ SameAnd n m ∧
      (m.Y = [] ∨ 4 ≤ m.R.length ∧
        (places m.X m.R).length + 2 * m.R.length < m.R.flatten.length) := by
  have hp := ho.no_pair ht hb.normal
  by_cases hy : n.Y = []
  · exact ⟨_, ho, hb, rfl, rfl, fun _ _ => rfl, ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩, .inl hy⟩
  by_cases hh : ∃ q ∈ n.Y, n.R.flatten.count q = 1
  · obtain ⟨q, hq, hc⟩ := hh
    obtain ⟨m, hm, hn, _, hx, hy', he, hv, _, hand⟩ :=
      ho.run.expose_column hb.normal hp hq hc
    have hop : Opt D s A m := by
      refine ⟨hm, ⟨?_⟩, fun t hr hs => Nat.le_trans (Nat.le_of_eq he) (ho.low t hr hs)⟩
      intro i hi
      have hi' : i ∈ n.X := hx ▸ hi
      change ∃ t, A t ∧ Same D (m.port i) t
      rw [hv i (List.mem_append_left _ hi')]
      exact ho.src.input i hi'
    obtain ⟨t, hopt, hbt, hx', he', hv', hand', hc'⟩ := hop.peel ⟨hn, hop.used, hop.live⟩ ht
    exact ⟨_, hopt, hbt, hx'.trans hx, he'.trans he,
      fun i hi => (hv' i (hx.symm ▸ hi)).trans (hv i (List.mem_append_left _ hi)),
      hand.trans hand', hc'⟩
  refine ⟨_, ho, hb, rfl, rfl, fun _ _ => rfl, ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩,
    .inr (cycle_size ho.run.lin hb.normal hp hy ?_)⟩
  intro i hi
  have := List.count_pos_iff.mpr (ho.run.lin.square.det.mem hi)
  have he : n.R.flatten.count i ≠ 1 := fun e => hh ⟨i, hi, e⟩
  omega
termination_by n.Y.length
decreasing_by
  rw [hy', List.length_erase_of_mem hq]
  have := List.length_pos_of_mem hq
  omega

#print axioms Opt.peel

end KnuthNet
