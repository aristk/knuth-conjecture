import KnuthConjecture.Network.CoreNetwork

set_option autoImplicit false

/-! # Exactly one outer occurrence of the cancelled pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

namespace OpenSum
variable (h : OpenSum σ n a q i j r p b)
include h

theorem rest_reads (hr : PairRest σ ρ (a i) (a j) b d) (hx : x ∈ n.X)
    (xi : x ≠ i) (xj : x ≠ j) : a x ∈ ρ.S ∧ Same ρ.Dom (n.port x) (coord (a x)) := by
  have inj {s} (hs : s ∈ n.X) := h.reads.injective h.opt
    (nonconstant h.inst (by have := h.big;omega)) hx hs
  have mem : a x ∈ ρ.Re := by
    have := hr.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hx))
    simpa [mt (inj h.left) xi,mt (inj h.right) xj] using this
  exact ⟨hr.clean.normal.realSub _ mem,(h.reads _ hx).2.restrict hr.sub⟩

theorem rest_fit (hr : PairRest σ ρ (a i) (a j) b d) (run : Runs ρ.Dom (target ρ) m)
    (hx : ∀ t ∈ m.X, t ∈ n.X ∧ t ≠ i ∧ t ≠ j) (hv : m.v = n.v) : Fit ρ m := by
  refine ⟨inst11_of_inst37 hr.clean,run,?_⟩
  intro t ht
  obtain ⟨tx,ti,tj⟩ := hx _ ht
  obtain ⟨hs,he⟩ := h.rest_reads hr tx ti tj
  rw [hv]
  exact atom_iff.mpr (.inr ⟨_,hs,he⟩)

theorem rest_fixed (hr : PairRest σ ρ (a i) (a j) b d) :
    Fixed ρ.Dom (n.port i) ∧ Fixed ρ.Dom (n.port j) := by
  have fi : Fixed ρ.Dom (n.port i) :=
    ((h.reads _ h.left).2.restrict hr.sub).fixed ⟨d,fun _ e => ((hr.dom _).mp e).2.2⟩
  have fq : Fixed ρ.Dom (n.port q) := h.fixed_q.restrict fun _ e => ⟨hr.sub _ e,hr.side _ e⟩
  have same : Same ρ.Dom (n.port i) (n.port j) := (h.signal.restrict hr.sub).symm.fixed fq
  exact ⟨fi,same.symm.fixed fi⟩

end OpenSum

namespace TwoCore

variable (h : TwoCore σ n a q i j r p b g T w H L)
include h

local notation "N" => n.coreNet q r g T H

theorem rest_trace (hr : PairRest σ ρ (a i) (a j) b d) :
    ∃ m f, InputTrace ρ.Dom (target ρ) N m [g.dst,T.dst,i,j] f ∧ Fit ρ m := by
  have hi := h.internal_id _ (List.mem_append_left _ h.left)
  have hj := h.internal_id _ (List.mem_append_left _ h.right)
  have ti := h.swap.internal_id _ (List.mem_append_left _ h.left)
  have tj := h.swap.internal_id _ (List.mem_append_left _ h.right)
  let M := [g.dst,T.dst,i,j]
  have sub : M ⊆ (N).X := by simp [Net.coreNet,M,h.left,h.right]
  have nd : M.Nodup := by simp [M,h.distinct,hi.symm,hj.symm,ti.symm,tj.symm,h.toRowPair.ne]
  have run := (h.run.restrict hr.sub).target
    (Same.of_eq (fun _ e => hr.answer _ (hr.sub _ e) (hr.side _ e)))
  have opp (x) (hx : ρ.Dom x) : Opp σ (a i) (a j) b x := ⟨hr.sub _ hx,hr.side _ hx⟩
  have fx (t) (ht : t ∈ M) : Fixed ρ.Dom ((N).port t) := by
    simp [M] at ht
    rcases ht with e | e | e | e <;> subst t
    · exact h.fixed.restrict opp
    · exact h.swap.fixed.restrict opp
    · exact (h.rest_fixed hr).1
    exact (h.rest_fixed hr).2
  have wide (s) (e : s ∈ (N).R) : 2 ≤ (omitNames M s).length := by
    have mem (t) (ht : t ∈ s) :=
      h.fit.run.lin.rows t (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase e,ht⟩)
    have eq : omitNames M s = omitNames [i,j] s := by
      apply List.filter_congr
      intro t ht
      simp [M,h.internal_id _ (mem t ht),h.swap.internal_id _ (mem t ht)]
    rw [eq]
    exact h.width _ (by simp) _ e
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.live (nonconstant hr.clean
    (by have := h.big;have := hr.price;omega)) sub nd fx wide
  refine ⟨_,_,tr,h.rest_fit hr tr.run ?_ tr.val⟩
  intro t ht
  rw [tr.inputs] at ht
  obtain ⟨hm,hn⟩ := mem_omit.mp ht
  simp [M] at hn
  exact ⟨(List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left hn.1)).resolve_left hn.2.1,hn.2.2⟩

theorem allowance : L.length + (refs H n.o).count g.dst + (refs H n.o).count T.dst +
    (N).d i + (N).d j ≤ 3 := by
  obtain ⟨ρ,hr⟩ := h.rest false
  obtain ⟨m,f,tr,fit⟩ := h.rest_trace hr
  have fee := tr.price
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    h.output_degree] at fee
  have ht : (N).d T.dst = (refs H n.o).count T.dst := by
    rw [Net.degree N (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    have he : T.dst ∉ (N).R.flatten := by
      rintro e
      exact h.swap.internal_id _ (h.turn.names.mem_iff.mpr ((h.turn.run h.fit.run).lin.rows _ e)) rfl
    rw [List.count_eq_zero.mpr he,Nat.zero_add]
    rfl
  have := h.fee
  have := (h.cost hr fit).1
  omega

theorem budget : (refs H n.o).count g.dst = 1 ∧
    L.length + (N).d i + (N).d j = 1 ∧ n.d i + n.d j = 3 := by
  have := h.allowance
  have := List.count_pos_iff.mpr h.seen
  have := List.count_pos_iff.mpr h.swap.seen
  have := h.position
  have := h.primary_degree h.right
  rw [count_once (h.basic.normal.distinct _ h.turn.row) h.jr] at this
  have := h.cost_lost
  have := h.repeat_one
  have := h.degrees h.left
  have := h.degrees h.right
  omega

end TwoCore

#print axioms TwoCore.budget
end KnuthNet
