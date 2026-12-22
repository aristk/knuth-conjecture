import KnuthConjecture.Network.PrivatePartner

set_option autoImplicit false

/-! # Savings from omitting a private partner before marking -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {d' : Nat}

theorem Earns.mono {l : Nat} (h : Earns n k q d') (hl : l ≤ d') : Earns n k q l := by
  unfold Earns at *
  omega

namespace Stage
variable (h : Stage σ n q g H k)
include h

theorem paid (after : AfterGate σ n a g H L) (hx : i ∈ k.X) (hi : i ∈ n.X)
    (hy : q ∈ n.Y) (off : i ∉ k.L) (earn : Earns n k q d') :
    ∃ l, Stage σ n q g H l ∧ Earns n l q (d' + 1) := by
  let l := {k with X := omitNames [i] k.X}
  have run : Runs σ.Dom (target σ) l :=
    h.run.omit_unused [i] (fun _ e => List.mem_singleton.mp e ▸ off)
  have no : i ∉ [q,g.dst] := by
    have ne : i ≠ g.dst := fun e => after.fit.run.chain.sep (List.mem_append_left _ hi)
      (mem_ids.mpr ⟨_,after.gate,e.symm⟩)
    simp [after.fit.run.lin.sep hi hy,ne]
  have sub : [q,g.dst] ⊆ l.X := fun _ e =>
    mem_omit.mpr ⟨h.inputs e,fun he => no (List.mem_singleton.mp he ▸ e)⟩
  have rest : omitNames [q,g.dst] l.X ⊆ n.X := by
    intro w hw
    obtain ⟨hl,hn⟩ := mem_omit.mp hw
    exact h.rest (mem_omit.mpr ⟨(mem_omit.mp hl).1,hn⟩)
  have eq : l.d q = k.d q := by
    rw [l.degree (List.mem_append_left _ (sub List.mem_cons_self)),
      k.degree (List.mem_append_left _ (h.inputs List.mem_cons_self))]
  have hl := length_omit_sub (M := [i]) (by simp [hx] : [i] ⊆ k.X) (by simp) h.run.lin.inputs
  have fee : l.price + 1 = k.price := by
    change l.X.length + 1 = k.X.length at hl
    have : l.gates = k.gates := rfl
    unfold Net.price
    omega
  exact ⟨l,⟨run,h.value,sub,rest,h.program,h.output,h.rows,h.wide⟩,by unfold Earns at *;omega⟩

theorem drop_row (he : e ∈ k.Y) (hr : r ∈ k.R) (hq : q ∉ r)
    (out : e ∉ (k.R.erase r).flatten) (off : e ∉ k.P) (earn : Earns n k q d') :
    let l := {k with Y := k.Y.erase e,R := k.R.erase r}
    Stage σ n q g H l ∧ Earns n l q (d' + (r.length - 2)) := by
  intro l
  have run : Runs σ.Dom (target σ) l := h.run.drop_row he hr out off
  have deg : k.d q = l.d q := by
    rw [l.degree (List.mem_append_left _ (show q ∈ l.X from h.inputs List.mem_cons_self)),
      k.degree (List.mem_append_left _ (h.inputs List.mem_cons_self)),
      (List.perm_cons_erase hr).flatten.count_eq,List.flatten_cons,List.count_append,
      List.count_eq_zero.mpr hq,Nat.zero_add]
  have p := List.perm_cons_erase hr
  have := p.flatten.length_eq
  have := p.length_eq
  have := h.run.price
  have := run.price
  refine ⟨⟨run,h.value,h.inputs,h.rest,h.program,h.output,
    fun _ e => h.rows (List.mem_of_mem_erase e),fun _ e => h.wide _ (List.mem_of_mem_erase e)⟩,?_⟩
  have := h.run.wide _ hr
  simp only [Earns,l,List.flatten_cons,List.length_append,List.length_cons] at *
  omega

end Stage

namespace AfterGate
variable (h : AfterGate σ n a g H L)
include h

theorem omit_gate (ge : g.reads e) (one : (refs n.G n.o).count e ≤ 1) : e ∉ refs H n.o := by
  have hd := (refs_perm h.perm n.o).count_eq (a := e)
  rw [hd,refs,arguments_refs,List.count_cons,List.count_cons,List.count_append] at one
  apply List.count_eq_zero.mp
  rcases ge with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at one <;> omega

theorem omit_primary (pv : PivotRow n q r) (gq : g.reads q) (gi : g.reads i)
    (hi : i ∈ n.X) (sole : n.d i = 1 ∨ i ∈ r) :
    ∃ k, Stage σ n q g H k ∧ Earns n k q (saving n q r + L.length + 1) := by
  let k := n.staged q g r H
  have st := h.staged pv
  have mem : i ∈ n.P := mem_ports.mpr ⟨gi.refs h.gate _,List.mem_append_left _ hi⟩
  have nd : i ∉ n.soleInputs r := by
    intro he
    obtain ⟨ir,_,hd⟩ := privateInputs.mem.mp he
    rw [List.count_append,(List.perm_cons_erase pv.row).flatten.count_eq,List.flatten_cons,List.count_append] at hd
    have := List.count_pos_iff.mpr ir
    have := List.count_pos_iff.mpr mem
    omega
  have hx : i ∈ k.X :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_omit.mpr ⟨hi,nd⟩))
  have fee : Earns n k q (saving n q r + L.length) := by
    unfold Earns
    rw [← Nat.add_assoc]
    exact Nat.le_of_eq (h.staged_price pv gq)
  refine st.paid h hx hi pv.aux ?_ fee
  have eq := n.degree (List.mem_append_left _ hi)
  rw [(List.perm_cons_erase pv.row).flatten.count_eq,List.flatten_cons,List.count_append] at eq
  have h1 := List.count_pos_iff.mpr (gi.refs h.gate n.o)
  have bounds : (refs n.G n.o).count i ≤ 1 ∧ (n.R.erase r).flatten.count i = 0 := by
    rcases sole with hd | ir
    · omega
    have := (h.degrees hi).2
    have := List.count_pos_iff.mpr ir
    omega
  intro he
  rcases List.mem_append.mp he with he | he
  · exact List.count_eq_zero.mp bounds.2 he
  exact h.omit_gate gi bounds.1 (mem_ports.mp he).1

end AfterGate
end KnuthNet
