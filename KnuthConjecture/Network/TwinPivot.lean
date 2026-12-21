import KnuthConjecture.Network.SixPivot

set_option autoImplicit false

/-! # One network realizing both phases up to the phases of its gates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

structure TwinPivot (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (r : Row) (m k : Net) (f : Wiring) : Prop extends SixPivot σ n a q t p r where
  trace : InputTrace (cut11 σ t p false).Dom (target (cut11 σ t p false)) (n.dropPivot q r) m [q] f
  old : m.X = omitNames (n.soleInputs r) n.X
  zero : bonus f n.G n.o = 0
  glue : RowGlue m k
  value' : k.v = n.v
  eq : ∀ b, Equality (cut11 σ t p b) k a

theorem SixPivot.twin (h : SixPivot σ n a q t p r) :
    ∃ m k f, TwinPivot σ n a q t p r m k f := by
  obtain ⟨m,f,tr,hx,hz,_,ho⟩ := h.restrict false
  have ht := h.fit.sub (h.sub true)
  have both := tr.twin (h.row.drop ht.run) h.distinct hz (h.fixed true) h.no_and
  obtain ⟨k,hk,hb,pk,vk,hh,gl⟩ := ho.tidy_track
    (nonconstant (h.full false).clean (by have := h.high false; omega)) both.holds
  have kv : k.v = n.v := vk.trans tr.val
  have kx := gl.inputs.trans hx
  have run (b) : Runs (cut11 σ t p b).Dom (target (cut11 σ t p b)) k := by
    cases b
    · exact hk.run
    refine ⟨hk.run.lin,hh,hk.run.wide,hk.run.chain,?_,?_⟩
    · rw [vk,gl.gates];exact both.sound
    rw [Net.port,vk,gl.out]
    exact both.result
  refine ⟨_,_,_,h,tr,hx,hz,gl,kv,fun b => ?_⟩
  have price := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at price
  change m.price + 1 + (n.dropPivot q r).d q + bonus f n.G n.o ≤ (n.dropPivot q r).price at price
  have rd := h.reads_after b kx kv
  have := h.row.dropped_price h.opt.run h.basic
  have := h.saved
  have := h.rank b
  have := h.price
  have := h.high b
  have hc := h.six_cost b
  unfold cost11 at hc
  obtain ⟨fee,opt⟩ := h.toEquality.paid (rd.fit (h.sub b).inst (run b)) (by omega) (by omega) (by omega)
  have ih := h.below.earlier (τ := cut11 σ t p b) (by omega)
  exact ⟨(h.full b).clean,h.high b,fee,opt,hb,rd,ih.lower,ih.lower.fullRank⟩

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem inputs : k.X = omitNames (n.soleInputs r) n.X := h.glue.inputs.trans h.old

theorem gates : k.G = rewrite f n.G := h.glue.gates.trans h.trace.prog

theorem output : f n.o = some k.o := by rw [h.glue.out]; exact h.trace.output

theorem mem (hi : i ∈ k.X) : i ∈ n.X ∧ i ∉ n.soleInputs r :=
  mem_omit.mp (h.inputs ▸ hi)

theorem aligned (b) : Aligned (cut11 σ t p b) :=
  h.below.balance _ (h.full b).clean (Nat.le_of_eq (h.rank b)) _ _ (h.eq b)

theorem located (b) : Ports (cut11 σ t p b) k a :=
  h.below.ports _ (h.full b).clean (Nat.le_of_eq (h.rank b)) _ _ (h.eq b)

theorem no_symmetry : ¬Symmetry (cut11 σ t p false) k a := by
  let τ := cut11 σ t p false
  rintro ⟨z,hz,ne,w,hw,read⟩
  have ht := Shift.lift hz (h.sub false).dom
  have hx := base τ
  have hy := dom_translate hx hz
  have diff (i) (e : i ∈ k.X) : xor (k.v τ.x0 i) (k.v (xorDir τ.x0 z) i) = w i := by
    rw [h.value',read _ e]
    exact h.reads.delta ht ((h.sub false).dom _ hx) _ (h.mem e).1
  have sub := (h.sub false).dom
  refine h.asymmetric ⟨_,ht,ne,_,h.fit.run.labels (sub _ hx) (sub _ hy) ?_,h.reads.delta ht (sub _ hx)⟩
  intro g hg hc
  obtain ⟨i,j,ei,ej,hm⟩ := h.trace.image h.run.chain h.distinct h.zero hg
    (fun e => h.no_and ⟨_,hg,hc,e⟩)
  have hk : {g with a := i, b := j} ∈ k.G := h.glue.gates.symm ▸ hm
  obtain ⟨ha,hb⟩ := (hw.gates _ hk).2 hc
  obtain ⟨ra,rb⟩ := box_refs hk k.o
  have eq (s l) (hs : s ∈ refs n.G n.o) (he : f s = some l)
      (hl : l ∈ refs k.G k.o) (he' : w l = false) :
      n.v τ.x0 s = n.v (xorDir τ.x0 z) s := by
    have hh := bxor_false145 ((hw.diff (h.eq false).fit.run hx hy diff _
      ((h.eq false).fit.run.chain.cover _ hl)).trans he')
    rw [h.value'] at hh
    have hf := h.trace.faithful s (h.run.chain.cover _ hs)
    rw [he] at hf
    exact hf.agree hx hy hh
  exact ⟨eq _ _ (box_refs hg n.o).1 ei ra ha,eq _ _ (box_refs hg n.o).2 ej rb hb⟩

end TwinPivot
#print axioms TwinPivot.no_symmetry
end KnuthNet
