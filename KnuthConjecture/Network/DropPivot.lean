import KnuthConjecture.Network.OppositeFaces

set_option autoImplicit false

/-! # Deleting a pivot row together with its private primary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {D : Domain} {s : Sig}

theorem Runs.omit_unused (h : Runs D s n) (M : List Nat) (hu : ∀ i ∈ M, i ∉ n.L) :
    Runs D s {n with X := omitNames M n.X} := by
  let k := {n with X := omitNames M n.X}
  have sub : k.U.Sublist n.U := List.filter_sublist.append_right _
  have keep (i) (hi : i ∈ n.L) : i ∈ k.U := by
    rcases List.mem_append.mp (h.lin.cover i hi) with e | e
    · exact List.mem_append_left _ (mem_omit.mpr ⟨e,fun hm => hu i hm hi⟩)
    exact List.mem_append_right _ e
  have hl : Lin k.X k.Y k.R n.P :=
    ⟨h.lin.names.sublist sub,fun _ e => keep _ (List.mem_append_left _ e),
      fun _ e => keep _ (List.mem_append_right _ e),h.lin.square⟩
  exact ⟨hl.program_ports n.G n.o,h.holds,h.wide,h.chain.narrow sub hl.ports,h.sound,h.result⟩

abbrev Net.soleInputs (n : Net) (r : Row) := privateInputs n.X n.R n.P r

def Net.dropPivot (n : Net) (q : Nat) (r : Row) : Net :=
  {n.turn q r with X := q :: omitNames (n.soleInputs r) n.X}

theorem MainCase.sole (h : MainCase σ n a) (hr : r ∈ n.R)
    (hi : i ∈ n.soleInputs r) (hj : j ∈ n.soleInputs r) : i = j := by
  obtain ⟨ir,ix,id⟩ := privateInputs.mem.mp hi
  obtain ⟨jr,jx,jd⟩ := privateInputs.mem.mp hj
  apply Classical.byContradiction
  intro ne
  rcases h.row_repeat hr ix jx ir jr ne with h' | h' <;>
    unfold Net.d Net.L at h' <;> omega

namespace PivotRow
variable (h : PivotRow n q r)
include h

theorem unused (hi : i ∈ n.soleInputs r) : i ∉ (n.turn q r).L := by
  obtain ⟨he,hx,hd⟩ := privateInputs.mem.mp hi
  have eq := h.count (i := i) (List.mem_append_left _ hx)
  change n.d i = 1 at hd
  have := List.count_pos_iff.mpr he
  exact List.count_eq_zero.mp (show (n.turn q r).d i = 0 by omega)

theorem drop (run : Runs D s n) : Runs D s (n.dropPivot q r) := by
  have hn : q ∉ n.soleInputs r := fun e => run.lin.out h.aux (privateInputs.mem.mp e).2.1
  have ht := (h.run run).omit_unused (n.soleInputs r) (fun _ e => h.unused e)
  have he : omitNames (n.soleInputs r) (n.turn q r).X = (n.dropPivot q r).X := by
    simp [Net.turn,Net.dropPivot,omitNames,hn]
  rw [he] at ht
  exact ht

theorem dropped_price (run : Runs D s n) (hb : Basic n) :
    (n.dropPivot q r).price + 2 + saving n q r =
      n.price + 3 + (n.dropPivot q r).d q := by
  have hx := length_omit_sub (M := n.soleInputs r)
    (fun _ e => (privateInputs.mem.mp e).2.1) ((hb.normal.distinct _ h.row).filter _) run.lin.inputs
  have eq := h.count (i := q) (List.mem_append_right _ h.aux)
  have turn := h.price run
  have fee : (n.dropPivot q r).price + (n.soleInputs r).length = (n.turn q r).price := by
    simp only [Net.price,Net.gates,Net.dropPivot,Net.turn,List.length_cons]
    omega
  have degree : (n.dropPivot q r).d q = (n.turn q r).d q := by
    rw [(n.dropPivot q r).degree (List.mem_append_left _ List.mem_cons_self),
      (n.turn q r).degree (List.mem_append_left _ List.mem_cons_self)]
    rfl
  have := hb.normal.wide _ h.row
  unfold saving directPrice
  change _ + 2 + (r.length - 2 + (n.d q - r.count q) + (n.soleInputs r).length) = _
  omega

end PivotRow

#print axioms PivotRow.dropped_price
end KnuthNet
