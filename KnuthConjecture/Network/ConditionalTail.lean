import KnuthConjecture.Network.TwinLift

set_option autoImplicit false

/-! # Cutting off the two corrections and their common AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

def Net.condTail (n : Net) (i j e d : Nat) (g : Box) (K : Rows) : Net :=
  {n with X := g.dst :: omitNames [i,j] n.X, Y := Duo.names n e d, R := K, G := n.G.erase g}

namespace Conditional
variable (h : Conditional σ ρ n a W u i j q e d g r s K)
include h

local notation "N" => n.condTail i j e d g K

theorem fresh : g.dst ∉ n.U :=
  fun h' => h.fit.run.chain.sep h' (mem_ids.mpr ⟨_,h.pair.gate.gate,rfl⟩)

theorem tailU {v} : v ∈ (N).U ↔ v = g.dst ∨
    (v ∈ n.U ∧ v ≠ i ∧ v ≠ j ∧ v ≠ e ∧ v ≠ d) := by
  have he := h.fit.run.lin.square.cols
  have ne := h.pair.ne
  simp only [Net.condTail,Net.U,Duo.names,List.cons_append,List.mem_cons,List.mem_append,mem_omit,
    List.mem_nil_iff,or_false,not_or,(he.erase e).mem_erase_iff,he.mem_erase_iff]
  have vi : v ∈ n.Y → v ≠ i := fun hv eq => h.fit.run.lin.out hv (eq.symm ▸ h.first.input)
  have vj : v ∈ n.Y → v ≠ j := fun hv eq => h.fit.run.lin.out hv (eq.symm ▸ h.second.input)
  have ve : v ∈ n.X → v ≠ e := fun hv => h.fit.run.lin.sep hv h.first.end'.aux
  have vd : v ∈ n.X → v ≠ d := fun hv => h.fit.run.lin.sep hv h.second.end'.aux
  grind

theorem unused_i : i ∉ K.flatten ∧ i ∉ refs n.G n.o := by
  have he := h.first.once
  rw [n.degree (List.mem_append_left _ h.first.input),h.pair.perm.flatten.count_eq,
    List.flatten_cons,List.flatten_cons,List.count_append,List.count_append] at he
  have := List.count_pos_iff.mpr (h.first.row.mem_iff.mpr (by simp : i ∈ [q,e,i]))
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

theorem unused_e : e ∉ refs (n.G.erase g) n.o := by
  have he := h.first.end'.port
  rw [Net.P,count_ports (show e ∈ n.U from List.mem_append_right _ h.first.end'.aux),
    (refs_perm (List.perm_cons_erase h.pair.gate.gate) _).count_eq,refs,
    List.count_cons,List.count_cons] at he
  apply List.count_eq_zero.mp
  rcases h.pair.one with e | e <;> simp only [← e,beq_self_eq_true,ite_true] at he <;> omega

theorem refs_mem {l} (hl : l ∈ refs (n.G.erase g) n.o) : l ∈ refs n.G n.o :=
  (refs_perm (List.perm_cons_erase h.pair.gate.gate) _).mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))

theorem tail_run : Runs σ.Dom (target σ) N := by
  have hl := h.pair.lin h.fit.run
  have sub : omitNames [i,j] n.X ++ Duo.names n e d ⊆ n.U :=
    fun _ e => List.mem_append.mpr ((List.mem_append.mp e).imp (fun e => (mem_omit.mp e).1)
      (fun e => List.mem_of_mem_erase (List.mem_of_mem_erase e)))
  have nd : (N).U.Nodup := List.nodup_cons.mpr ⟨fun e => h.fresh (sub e),
    hl.names.sublist (List.filter_sublist.append_right _)⟩
  have old := h.pair.tailsub
  refine ⟨⟨nd,?_,fun _ e => (mem_ports.mp e).2,hl.square⟩,h.fit.run.holds.subset old,
    fun _ he => h.fit.run.wide _ (old he),?_,fun _ he => h.fit.run.sound _ (List.mem_of_mem_erase he),
    h.fit.run.result⟩
  · intro l he
    have hu := h.fit.run.lin.rows _ (List.mem_flatten.mp he |>.elim
      (fun r hr => List.mem_flatten.mpr ⟨r,old hr.1,hr.2⟩))
    exact h.tailU.mpr (.inr ⟨hu,fun e => h.unused_i.1 (e ▸ he),fun e => h.swap.unused_i.1 (e ▸ he),
      fun e => h.pair.tail.1 (e ▸ he),fun e => h.pair.tail.2 (e ▸ he)⟩)
  have hc := h.fit.run.chain.cut_gate h.pair.gate.gate
  apply hc.change
  · intro l he hu
    apply h.tailU.mpr
    rcases List.mem_cons.mp hu with e | hu
    · exact .inl e
    exact .inr ⟨hu,fun e => h.unused_i.2 (h.refs_mem (e ▸ he)),
      fun e => h.swap.unused_i.2 (h.refs_mem (e ▸ he)),
      fun e => h.unused_e (e ▸ he),fun e => h.swap.unused_e (e ▸ he)⟩
  intro l he
  exact hc.sep (List.mem_cons.mpr ((h.tailU.mp he).imp_right And.left))

theorem live : Live (N).G (N).o := by
  intro A ha
  have old := List.mem_of_mem_erase ha
  have no (l) (hl : l ∈ n.U) : A.dst ≠ l :=
    fun eq => h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,old,eq⟩)
  have hm := (refs_perm (List.perm_cons_erase h.pair.gate.gate) n.o).mem_iff.mp
    (h.basic.live _ old)
  exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (no _ h.pair.gate.left))).resolve_left
    (no _ h.pair.gate.right)

theorem fee : (N).price + 4 = n.price := by
  have len := length_omit_sub (M := [i,j]) (by simp [h.first.input,h.second.input])
    (by simp [h.distinct]) h.fit.run.lin.inputs
  have odd := h.pair.perm.flatten.length_eq
  have num := h.pair.perm.length_eq
  have wide := h.tail_run.price
  have fee := h.fit.run.price
  have gg := (List.perm_cons_erase h.pair.gate.gate).length_eq
  simp only [Net.condTail,List.length_cons,List.length_nil,List.flatten_cons,List.length_append,
    h.first.row.length_eq,h.second.row.length_eq] at odd num wide len gg ⊢
  omega

end Conditional
#print axioms Conditional.tail_run
end KnuthNet
