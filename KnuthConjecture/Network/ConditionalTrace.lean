import KnuthConjecture.Network.ConditionalTail

set_option autoImplicit false

/-! # The equality on the signs outside the conditional triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

structure ConditionalTrace (σ ρ : State145) (n : Net) (a : Nat → Nat) (W : List Nat)
    (u i j q e d : Nat) (g : Box) (r s : Row) (K : Rows) (m k : Net) (f : Wiring) : Prop
    extends Conditional σ ρ n a W u i j q e d g r s K where
  trace : InputTrace ρ.Dom (target ρ) (n.condTail i j e d g K) m [g.dst] f
  once : (n.condTail i j e d g K).d g.dst = 1
  zero : bonus f (n.G.erase g) n.o = 0
  glue : RowGlue m k
  value : k.v = n.v
  inputs : k.X = omitNames [i,j] n.X
  eq : Equality ρ k a

namespace Conditional
variable (h : Conditional σ ρ n a W u i j q e d g r s K)
include h

local notation "N" => n.condTail i j e d g K

theorem outside_rows : g.dst ∉ K.flatten :=
  fun he => h.fresh (h.fit.run.lin.rows _ (List.mem_flatten.mp he |>.elim
    (fun r hr => List.mem_flatten.mpr ⟨r,h.pair.tailsub hr.1,hr.2⟩)))

theorem width (L) (hl : L ∈ K) : omitNames [g.dst] L = L := by
  refine List.filter_eq_self.mpr fun l he => ?_
  have ne : l ≠ g.dst := fun e => h.outside_rows (List.mem_flatten.mpr ⟨_,hl,e ▸ he⟩)
  simp [ne]

theorem present : g.dst ∈ refs (n.G.erase g) n.o := by
  have hh := (refs_perm (List.perm_cons_erase h.pair.gate.gate) n.o).mem_iff.mp
    (h.basic.live _ h.pair.gate.gate)
  exact (List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left (fun e => h.fresh
    (e.symm ▸ h.pair.gate.left)))).resolve_left (fun e => h.fresh (e.symm ▸ h.pair.gate.right))

theorem project : ∃ m k f, ConditionalTrace σ ρ n a W u i j q e d g r s K m k f := by
  have high := h.large_after
  have vary := nonconstant h.equal.clean (by omega)
  have run := (h.tail_run.restrict h.sub).target (Same.of_eq h.equal.answer)
  have dx : g.dst ∈ (N).X := List.mem_cons_self
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.live vary
    (M := [g.dst]) (by simp [dx]) (by simp) (by simpa [Net.condTail,Net.port] using h.result)
    (by intro L he;rw [h.width _ he];exact Nat.le_trans (by decide) (h.tail_run.wide _ he))
  have hx : m.X = omitNames [i,j] n.X := by
    rw [tr.inputs]
    change omitNames [g.dst] (g.dst :: _) = _
    simp only [omitNames,List.filter_cons,List.contains_cons,beq_self_eq_true,
      Bool.true_or,Bool.not_true,ite_false,Bool.false_eq_true]
    exact List.filter_eq_self.mpr fun l hl => by
      simp [show l ≠ g.dst from fun e => h.fresh (List.mem_append_left _ (e ▸ (List.mem_filter.mp hl).1))]
  have pos : 0 < (N).d g.dst := List.count_pos_iff.mpr (List.mem_append_right _
    (mem_ports.mpr ⟨h.present,List.mem_append_left _ dx⟩))
  have fee := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,show (N).G = n.G.erase g from rfl,show (N).o = n.o from rfl] at fee
  have := h.fee
  have := h.price
  have := h.equal.rank
  have := h.equal.price
  have fit := (h.reads_after hx tr.val).fit (inst11_of_inst37 h.equal.clean) tr.run
  obtain ⟨pr,ho⟩ := h.toEquality.paid fit (by omega) (by omega) (by omega)
  obtain ⟨k,hk,hb,pk,vk,_,gl⟩ := ho.tidy_track vary tr.run.holds
  have hv : k.v = n.v := vk.trans tr.val
  have ih := h.below.earlier (τ := ρ) (by omega)
  exact ⟨_,_,_,h,tr,by omega,by omega,gl,hv,gl.inputs.trans hx,
    h.equal.clean,high,by omega,hk,hb,h.reads_after (gl.inputs.trans hx) hv,ih.lower,ih.lower.fullRank⟩

theorem balanced_after : Balanced ρ := by
  obtain ⟨_,_,_,ht⟩ := h.project
  have ha := h.below.balance _ h.equal.clean (by have := h.equal.rank;omega) _ _ ht.eq
  exact ha.balanced h.equal.clean h.free_after

end Conditional

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem gates : k.G = rewrite f (n.G.erase g) := h.glue.gates.trans h.trace.prog

theorem output : f n.o = some k.o := by rw [h.glue.out]; exact h.trace.output

theorem mem (hc : c ∈ k.X) : c ∈ n.X ∧ c ≠ i ∧ c ≠ j := by
  rw [h.inputs] at hc
  simpa [mem_omit] using hc

theorem old (hc : c ∈ k.X) : c ∈ (N).X :=
  List.mem_cons_of_mem _ (h.inputs ▸ hc)

theorem count : (refs (n.G.erase g) n.o).count g.dst = 1 := by
  have hh := h.once
  rw [(N).degree (List.mem_append_left _ List.mem_cons_self),
    show (N).R = K from rfl,List.count_eq_zero.mpr h.outside_rows,Nat.zero_add] at hh
  exact hh

theorem distinct_gate : ∀ A ∈ n.G.erase g, A.a ≠ A.b :=
  fun _ e => h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (List.mem_of_mem_erase e)

end ConditionalTrace
#print axioms Conditional.balanced_after
end KnuthNet
