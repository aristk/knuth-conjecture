import KnuthConjecture.Network.CutOutputs

set_option autoImplicit false

/-! # Price and input counts of the pruned graph -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

def arguments (L : Program) := (L.map fun t => [t.a,t.b]).flatten

theorem mem_arguments : c ∈ arguments L ↔ ∃ t ∈ L, t.reads c := by
  induction L with
  | nil => simp [arguments]
  | cons a L ih => simp [arguments,Box.reads] at ih ⊢;grind

theorem arguments_refs : refs (L ++ H) o = arguments L ++ refs H o := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [refs,ih,arguments]

def Net.coreNet (n : Net) (q : Nat) (r : Row) (g T : Box) (H : Program) : Net :=
  {n with X := g.dst :: T.dst :: n.X, Y := n.Y.erase q, R := n.R.erase r, G := H}

namespace TwoCore

variable (h : TwoCore σ n a q i j r p b g T w H L)
include h

theorem distinct : g.dst ≠ T.dst := fun e => h.toTwoReaders.ne
  (h.fit.run.chain.same_box h.gate h.other e)

theorem internal_id (l) (hl : l ∈ n.U) : l ≠ g.dst :=
  fun e => h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,h.gate,e.symm⟩)

theorem inputs (l) : l ∈ (n.coreNet q r g T H).U ↔
    l ∈ g.dst :: T.dst :: n.U ∧ l ≠ q := by
  have nd := (List.nodup_append.mp h.fit.run.lin.names).2.1
  simp only [Net.coreNet,Net.U,List.mem_append,List.mem_cons,nd.mem_erase_iff]
  have := h.internal_id _ (List.mem_append_right _ h.turn.aux)
  have := h.swap.internal_id _ (List.mem_append_right _ h.turn.aux)
  have hn := h.fit.run.lin.out h.turn.aux
  grind

theorem run : Runs σ.Dom (target σ) (n.coreNet q r g T H) := by
  have aux := h.turn.run h.fit.run
  have nd : (g.dst :: T.dst :: n.U).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp [h.distinct,
      show g.dst ∉ n.U from fun e => h.internal_id _ e rfl],
      List.nodup_cons.mpr ⟨fun e => h.swap.internal_id _ e rfl,h.fit.run.lin.names⟩⟩
  have sub : (n.coreNet q r g T H).U.Sublist (g.dst :: T.dst :: n.U) :=
    (List.erase_sublist.append_left n.X).cons_cons _ |>.cons_cons _
  refine ⟨⟨nd.sublist sub,?_,fun _ e => (mem_ports.mp e).2,h.turn.minor⟩,aux.holds,aux.wide,
    h.core.change (fun i hi he => (h.inputs _).mpr ⟨he,fun e => h.gone (e ▸ hi)⟩)
      (fun _ e => h.core.sep (sub.subset e)),fun _ he => h.fit.run.sound _ (h.old he).1,h.fit.run.result⟩
  intro l hl
  exact (h.inputs _).mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (h.turn.names.mem_iff.mpr (aux.lin.rows _ hl))),fun e => h.count.1 (e ▸ hl)⟩

theorem fee : (n.coreNet q r g T H).price + L.length + 1 = n.price := by
  have he := h.turn_price
  simp only [Net.price,Net.gates,Net.turn,Net.coreNet,h.perm.length_eq,List.length_append,
    List.length_cons] at he ⊢
  omega

theorem output_degree :
    (n.coreNet q r g T H).d g.dst = (refs H n.o).count g.dst := by
  rw [(n.coreNet q r g T H).degree (List.mem_append_left _ List.mem_cons_self)]
  have he : g.dst ∉ (n.coreNet q r g T H).R.flatten := by
    rintro e
    exact h.internal_id _ (h.turn.names.mem_iff.mpr ((h.turn.run h.fit.run).lin.rows _ e)) rfl
  rw [List.count_eq_zero.mpr he,Nat.zero_add]
  rfl

theorem primary_degree (hx : x ∈ n.X) :
    n.d x = r.count x + (arguments L).count x + (n.coreNet q r g T H).d x := by
  have hu := List.mem_append_left n.Y hx
  have hf (l : Box) (hl : l ∈ n.G) (ha : l.conj = true) (hq : l.reads q) :
      l.a ≠ x ∧ l.b ≠ x := by
    have no : ¬l.reads x := fun e => h.toBranchRow.internal hl ha hq e hx
    exact ⟨Ne.symm (not_or.mp no).1,Ne.symm (not_or.mp no).2⟩
  obtain ⟨ag,bg⟩ := hf _ h.gate h.conj h.arg
  obtain ⟨at',bt⟩ := hf _ h.other h.and₂ h.next
  rw [h.turn.count hu,(n.turn q r).degree (h.turn.names.mem_iff.mp hu),
    (n.coreNet q r g T H).degree (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))]
  simp [Net.turn,Net.coreNet,(refs_perm h.perm _).count_eq,refs,arguments_refs,
    ag,bg,at',bt,List.count_append]
  omega

theorem position :
    n.d i = 1 + (arguments L).count i + (n.coreNet q r g T H).d i := by
  rw [h.primary_degree h.left,count_once (h.basic.normal.distinct _ h.turn.row) h.ir]

theorem cost_lost : (arguments L).count i + (arguments L).count j ≤ L.length := by
  have each (l) (hl : l ∈ L) : [l.a,l.b].count i + [l.a,l.b].count j ≤ 1 := by
    have mem := h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left H hl)))
    have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ mem
    have no : l.reads i → l.reads j → False := by
      intro hi hj
      apply h.opt.no_copy (nonconstant h.inst (by have := h.big;omega)) mem
        (List.mem_append_right _ h.turn.aux)
      have := h.fit.run.sound _ mem
      rw [Box.ok,h.linear_i mem hi] at this
      refine Same.trans this (Same.trans (Same.of_eq ?_) h.signal.symm)
      intro x _
      rcases Box.inputs hi hj h.toRowPair.ne with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [e,f,Bool.xor_comm,wire]
    have := h.toRowPair.ne
    unfold Box.reads at no
    simp [List.count_cons]
    grind
  suffices ∀ J : Program, J ⊆ L → (arguments J).count i + (arguments J).count j ≤ J.length from
    this L (fun _ e => e)
  intro J
  induction J with
  | nil => simp [arguments]
  | cons a J ih =>
    intro hs
    have := each _ (hs List.mem_cons_self)
    have := ih (fun _ e => hs (List.mem_cons_of_mem _ e))
    rw [show arguments (a::J) = [a.a,a.b] ++ arguments J from rfl,
      List.count_append,List.count_append,List.length_cons]
    omega

end TwoCore

#print axioms TwoCore.run
end KnuthNet
