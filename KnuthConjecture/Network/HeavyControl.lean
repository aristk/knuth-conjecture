import KnuthConjecture.Network.LiftArms

set_option autoImplicit false

/-! # A common correction must branch after losing both private rows -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem reflected (hl : l ∈ refs m.G m.o) : l ∈ refs n.G n.o := by
  have move (t) (ht : t ∈ refs (n.G.erase g) n.o) (he : f t = some l) : l ∈ refs n.G n.o := by
    by_cases ne : t = l
    · exact h.refs_mem (ne ▸ ht)
    obtain ⟨T,hp,_⟩ := h.relay ht he ne
    exact h.refs_mem ((h.source hp).refs hp.1 _)
  have he := arguments_refs (L := m.G) (H := []) (o := m.o)
  rw [List.append_nil,refs] at he
  rw [he,List.mem_append,List.mem_singleton] at hl
  rcases hl with hl | rfl
  · obtain ⟨A,ha,hr⟩ := mem_arguments.mp hl
    obtain ⟨B,hb,im⟩ := h.origin (h.glue.gates.symm ▸ ha)
    obtain ⟨t,ht,eq⟩ := Box.reads.preimage im hr
    exact move t (ht.refs hb _) eq
  exact move n.o (answer_ref _ _) h.trace.output

theorem opt_after : Opt ρ.Dom (target ρ) (Input ρ) m := by
  have fit := (h.reads_after (h.glue.inputs.symm.trans h.inputs)
    h.trace.val).fit (inst11_of_inst37 h.equal.clean) h.trace.run
  have fee := h.trace.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,h.once] at fee
  have := h.equal.rank
  have := h.price
  have := h.equal.price
  have := h.fee
  have := h.large_after
  exact (h.toEquality.paid fit (by omega) (by omega) (by omega)).2

theorem heavy (hl : l ∈ (N).U) (ne : l ≠ g.dst) (hr : l ∈ r) (hs : l ∈ s) :
    l ∈ n.Y ∧ 4 ≤ n.d l := by
  obtain ⟨hu,li,lj,_,_⟩ := ((h.tailU).mp hl).resolve_left ne
  have left := List.count_pos_iff.mpr hr
  have right := List.count_pos_iff.mpr hs
  have eq := n.degree hu
  rw [h.pair.perm.flatten.count_eq,List.flatten_cons,List.flatten_cons,
    List.count_append,List.count_append] at eq
  have present : l ∈ m.U := h.trace.arrives _ hl _ (h.initial hl ne)
  have mem : l ∈ m.X ↔ l ∈ n.X := by
    rw [← h.glue.inputs,h.inputs,mem_omit]
    simp [li,lj]
  have zero : l ∉ refs n.G n.o → (refs m.G m.o).count l = 0 :=
    fun hno => List.count_eq_zero.mpr (fun hm => hno (h.reflected hm))
  have count := m.degree present
  rw [h.rows.flatten.count_eq] at count
  rcases List.mem_append.mp hu with hx | hy
  · have := (h.degrees hx).2
    have := List.count_pos_iff.mpr (h.opt_after.used _ (mem.mpr hx))
    change 0 < m.d l at this
    have hh := zero (List.count_eq_zero.mp (by omega))
    omega
  have hm := (List.mem_append.mp present).resolve_left (fun e => h.fit.run.lin.out hy (mem.mp e))
  have hd : 2 ≤ m.d l := h.opt_after.paid _ hm
  have pos := List.count_pos_iff.mpr (h.trace.run.lin.square.det.mem hm)
  rw [h.rows.flatten.count_eq] at pos
  refine ⟨hy,?_⟩
  apply Nat.le_of_not_gt
  intro hn
  have hh := zero (List.count_eq_zero.mp (by omega))
  omega

end ConditionalTrace

namespace Conditional
variable (h : Conditional σ ρ n a W u i j q e d g r s K)
include h

theorem control : q ∈ n.Y ∧ 4 ≤ n.d q ∧ q ∈ r ∧ q ∈ s := by
  obtain ⟨_,_,_,hc⟩ := h.project
  have hr := h.first.row.mem_iff.mpr (by simp : q ∈ [q,e,i])
  have hs := h.second.row.mem_iff.mpr (by simp : q ∈ [q,d,j])
  have hu := h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.first.end'.row,hr⟩)
  have nd := h.first.row.nodup_iff.mp (h.basic.normal.distinct _ h.first.end'.row)
  have nd' := h.second.row.nodup_iff.mp (h.basic.normal.distinct _ h.second.end'.row)
  simp at nd nd'
  have pair := hc.heavy (h.tailU.mpr (.inr ⟨hu,nd.1.2,nd'.1.2,nd.1.1,nd'.1.1⟩))
    (fun e => h.fresh (e ▸ hu)) hr hs
  exact ⟨pair.1,pair.2,hr,hs⟩

end Conditional
end KnuthNet
