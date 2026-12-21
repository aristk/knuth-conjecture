import KnuthConjecture.Network.BlockingSign

set_option autoImplicit false

/-! # Turning an auxiliary into an input

Deleting a pivot row leaves an invertible system on the remaining
unknowns. Before substituting a value, keep the old layout and the
precise count of all occurrences outside the removed row.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n m : Net} {D : Domain} {s : Sig} {q i j : Nat} {r : Row}
  {σ : State145} {a : Nat → Nat}

def Net.turn (n : Net) (q : Nat) (r : Row) : Net :=
  {n with X := q :: n.X, Y := n.Y.erase q, R := n.R.erase r}

structure PivotRow (n : Net) (q : Nat) (r : Row) : Prop where
  aux : q ∈ n.Y
  row : r ∈ n.R
  minor : Square (n.Y.erase q) (n.R.erase r)

namespace PivotRow

variable (h : PivotRow n q r)
include h

theorem names : n.U.Perm (n.turn q r).U :=
  ((List.perm_cons_erase h.aux).append_left n.X).trans List.perm_middle

theorem run (hr : Runs D s n) : Runs D s (n.turn q r) := by
  have sub : (n.R.erase r).flatten ⊆ n.R.flatten := by
    intro k hk
    obtain ⟨b,hb,hk⟩ := List.mem_flatten.mp hk
    exact List.mem_flatten.mpr ⟨b,List.mem_of_mem_erase hb,hk⟩
  exact ⟨⟨h.names.nodup_iff.mp hr.lin.names,fun _ e => h.names.mem_iff.mp (hr.lin.rows _ (sub e)),
    fun _ e => (mem_ports.mp e).2,h.minor⟩,
    hr.holds.subset fun _ hb => List.mem_of_mem_erase hb,
    fun _ hb => hr.wide _ (List.mem_of_mem_erase hb),
    hr.chain.change (fun _ _ he => h.names.mem_iff.mp he)
      (fun _ he => hr.chain.sep (h.names.mem_iff.mpr he)),hr.sound,hr.result⟩

theorem price (hr : Runs D s n) :
    (n.turn q r).price + r.length = n.price + 3 := by
  have := hr.price
  have p := (h.run hr).price
  have hp := List.perm_cons_erase h.row
  have e := hp.flatten.length_eq
  have f := hp.length_eq
  simp only [Net.turn,List.length_cons,List.flatten_cons,List.length_append] at e f p ⊢
  omega

theorem count (hi : i ∈ n.U) :
    n.d i = r.count i + (n.turn q r).d i := by
  rw [n.degree hi,(n.turn q r).degree (h.names.mem_iff.mp hi),
    (List.perm_cons_erase h.row).flatten.count_eq,List.flatten_cons,List.count_append]
  exact Nat.add_assoc _ _ _

theorem one (hb : Basic n) (i) (hi : i ∈ n.U) (he : i ∈ r) :
    n.d i = (n.turn q r).d i + 1 := by
  rw [h.count hi,count_once (hb.normal.distinct _ h.row) he,Nat.add_comm]

theorem width (hb : Basic n) (ho : NoPair n.R) (hr : Runs D s n)
    (M : List Nat) (hm : M ⊆ r) :
    ∀ b ∈ (n.turn q r).R, 2 ≤ (omitNames M b).length := by
  intro b hmem
  obtain ⟨ne,he⟩ := hr.lin.square.rows.mem_erase_iff.mp hmem
  by_cases hx : ∃ t ∈ b, t ∈ M
  · obtain ⟨t,ht,ht'⟩ := hx
    have eq : omitNames M b = omitNames [t] b := by
      apply List.filter_congr
      intro i hi
      have iff : i ∈ M ↔ i = t := ⟨fun hm' => ho b he r h.row ne i hi (hm hm') t ht (hm ht'),
        fun e => e.symm ▸ ht'⟩
      simp [iff]
    rw [eq]
    exact (single_width hb _ _ he).1
  have eq : omitNames M b = b := List.filter_eq_self.mpr fun i hi => by
    simp [show i ∉ M from fun hu => hx ⟨i,hi,hu⟩]
  rw [eq]
  have := hr.wide b he
  omega

end PivotRow

theorem Runs.row_pivot (h : Runs D s n) (hr : r ∈ n.R) :
    ∃ q ∈ r, PivotRow n q r := by
  obtain ⟨q,hq,hqr,minor⟩ := (h.lin.square.perm (List.perm_cons_erase hr)).pick
  exact ⟨q,hqr,hq,hr,minor⟩

theorem MainCase.row_repeat (h : MainCase σ n a) (hr : r ∈ n.R)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ir : i ∈ r) (jr : j ∈ r) (ne : i ≠ j) :
    n.d i = 2 ∨ n.d j = 2 := by
  have := h.degrees hi
  have := h.degrees hj
  apply Classical.byContradiction
  intro hn
  exact ne (h.opt.no_private_row h.basic h.inst h.reads h.lowerIH (by have := h.big; omega)
    (by have := h.price; omega) hr (privateInputs.mem.mpr ⟨ir,hi,show n.d i = 1 by omega⟩)
    (privateInputs.mem.mpr ⟨jr,hj,show n.d j = 1 by omega⟩))

#print axioms PivotRow.run
#print axioms PivotRow.width
#print axioms MainCase.row_repeat

end KnuthNet
