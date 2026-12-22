import KnuthConjecture.Network.DropPivot

set_option autoImplicit false

/-! # Exact restrictions and the absence of an AND at a six-unit pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

structure SixPivot (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (r : Row) : Prop extends AuxFace σ n a q t p where
  row : PivotRow n q r
  saved : saving n q r = 6
  six_cost : ∀ b, cost11 σ t p b = 6
  full : ∀ b, FullFace σ (cut11 σ t p b) t b

theorem MainCase.six_pivot (h : MainCase σ n a) (hs : SupportRows n q I J) (hr : r ∈ I)
    (he : 6 ≤ saving n q r) : ∃ t p, SixPivot σ n a q t p r := by
  obtain ⟨_,_,hf⟩ := h.aux_face hs.aux
  exact ⟨_,_,hf,hs.pivot h.fit.run hr,(hf.both hs hr he false).1,
    fun b => (hf.both hs hr he b).2.1,fun b => FullFace.cut h.inst h.free hf.linear hf.pivot
      hf.odd (hf.both hs hr he b).2.2 (hf.both hs hr he b).2.1⟩

namespace SixPivot
variable (h : SixPivot σ n a q t p r)
include h

theorem high (b) : 16 ≤ phi11 (cut11 σ t p b) := by
  have hc := h.six_cost b
  unfold cost11 at hc
  have := h.big
  omega

theorem run : Runs σ.Dom (target σ) (n.dropPivot q r) := h.row.drop h.fit.run

theorem distinct : ∀ g ∈ n.G, g.a ≠ g.b :=
  h.opt.different (nonconstant h.inst (by have := h.big; omega))

theorem reads_after (b) (hx : m.X = omitNames (n.soleInputs r) n.X) (hv : m.v = n.v) :
    Reads (cut11 σ t p b) m a := by
  intro i hi
  rw [hx] at hi
  have hm := (mem_omit.mp hi).1
  rw [Net.port,hv]
  exact ⟨(h.full b).clean.normal.realSub _ ((h.full b).perm.mem_iff.mp
    (h.read_real (List.mem_map_of_mem hm))),(h.reads _ hm).2.restrict (h.sub b).dom⟩

theorem restrict (b) : let τ := cut11 σ t p b
    ∃ m f, InputTrace τ.Dom (target τ) (n.dropPivot q r) m [q] f ∧
      m.X = omitNames (n.soleInputs r) n.X ∧ bonus f n.G n.o = 0 ∧
      phi11 τ = (m.price : Int) + 6 ∧ Opt τ.Dom (target τ) (Input τ) m := by
  intro τ
  have ht := h.fit.sub (h.sub b)
  have hp := h.high b
  obtain ⟨m,f,tr⟩ := (h.row.drop ht.run).trace_inputs h.basic.live (varies_large ht.inst (by omega))
    (M := [q]) (by simp [Net.dropPivot]) (by simp) (by simpa [Net.dropPivot,Net.turn,Net.port] using h.fixed b)
    (fun s he => (single_width h.basic q _ (List.mem_of_mem_erase he)).1)
  have hx : m.X = omitNames (n.soleInputs r) n.X := by
    rw [tr.inputs]
    change omitNames [q] (q :: _) = _
    simp only [omitNames,List.filter_cons,List.contains_cons,beq_self_eq_true,
      Bool.true_or,Bool.not_true,ite_false,Bool.false_eq_true]
    exact List.filter_eq_self.mpr fun k hk => by
      simp [show k ≠ q from h.opt.run.lin.sep (List.mem_filter.mp hk).1 h.aux]
  have fit := (h.reads_after b hx tr.val).fit ht.inst tr.run
  have he := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at he
  change m.price + 1 + (n.dropPivot q r).d q + bonus f n.G n.o ≤ (n.dropPivot q r).price at he
  have := h.row.dropped_price h.opt.run h.basic
  have := h.saved
  have := h.rank b
  have := h.price
  have hc := h.six_cost b
  unfold cost11 at hc
  obtain ⟨fee,ho⟩ := h.toEquality.paid fit (by omega) (by omega) (by omega)
  exact ⟨_,_,tr,hx,by omega,fee,ho⟩

theorem no_and : ¬AndInput n q := by
  rintro ⟨g,hg,hc,hr⟩
  obtain ⟨b,hb⟩ := h.opt.run.blocking_cut h.fit.inst h.linear h.value h.pivot h.odd hg hc hr
  obtain ⟨_,_,tr,_,hz,_⟩ := h.restrict b
  exact tr.no_fix h.run.chain (fun k hk ea eb => h.distinct _ hk
    ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)) hz
    (List.mem_append_left _ List.mem_cons_self) hg hr List.mem_cons_self hb

end SixPivot
#print axioms SixPivot.no_and
end KnuthNet
