import KnuthConjecture.Network.ComparisonMotion

set_option autoImplicit false

/-! # Tracking the ordinary gates at an exact comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

structure PairTrace (σ τ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (b : Bool) (m k z : Net) (f : Wiring) : Prop
    extends BranchRow σ n a q i j r p where
  cmp : KnuthChart.Comparison σ τ (a i) (a j) p b
  trace : InputTrace τ.Dom (target τ) (n.turn q r) m [q] f
  old : m.X = n.X
  zero : bonus f n.G n.o = 0
  rename : Identified m z i j
  optimal : Opt τ.Dom (target τ) (Input τ) z
  eq : Equality τ k a
  inputs : k.X = z.X
  value : k.v = z.v
  gates : k.G = z.G
  output : k.o = z.o
  degree : ∀ t ∈ k.X, k.d t = z.d t

theorem BranchRow.restrict (h : BranchRow σ n a q i j r p)
    (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) :
    ∃ m k z f, PairTrace σ τ n a q i j r p b m k z f := by
  have hp := h.big
  have hv := h.price
  have hc := cmp.price
  have hr := cmp.rank
  have nc := nonconstant cmp.clean (by omega)
  have no := nonconstant h.inst (by omega)
  have hh : τ = side σ a i j p b := cmp.chart
  subst τ
  obtain ⟨m,f,tr,mx,fit,fee⟩ := h.trace b (by omega)
  have mv : m.v = n.v := tr.val
  obtain ⟨z,run,id,_⟩ := fit.run.identify_full (mx.symm ▸ h.left) (mx.symm ▸ h.right)
    h.ne (by rw [Net.port,Net.port,mv];exact (h.clash b).symm) nc
  have rd : Reads (side σ a i j p b) z a := by
    intro t ht
    rw [id.inputs,mx] at ht
    obtain ⟨ne,ht⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp ht
    rw [Net.port,id.values,mv]
    exact ⟨cmp.clean.normal.realSub _ ((cmp.real _).mpr ⟨h.read_real (List.mem_map_of_mem ht),
      fun e => ne (h.reads.injective h.opt no ht h.right e)⟩),(h.reads _ ht).2.restrict cmp.sub.dom⟩
  have := h.three
  have := id.price
  obtain ⟨fee',ho⟩ := h.toEquality.paid (rd.fit cmp.sub.inst run) (by omega) (by omega) (by omega)
  obtain ⟨k,hk,hb,pk,hx,vk,hg,he,_,d⟩ := ho.tidy_with nc run.holds
  refine ⟨m,k,z,f,h,cmp,tr,mx,by omega,id,ho,⟨cmp.clean,by omega,by omega,hk,hb,?_,
    h.below.earlier (by omega) |>.lower,fun _ ht hd => h.rankIH _ ht (by omega)⟩,hx,vk,hg,he,?_⟩
  · intro t ht
    rw [Net.port,vk]
    exact rd _ (hx ▸ ht)
  intro t ht
  have hm : t ∈ z.X := hx ▸ ht
  rw [k.degree (List.mem_append_left _ ht),z.degree (List.mem_append_left _ hm),d _ hm,hg,he]

theorem BranchRow.exact (h : BranchRow σ n a q i j r p) :
    ∃ τ b, KnuthChart.Comparison σ τ (a i) (a j) p b ∨ KnuthChart.Comparison σ τ (a j) (a i) p b := by
  obtain ⟨b,hb⟩ := h.light
  obtain ⟨_,hc,_⟩ := h.four (Int.le_of_eq hb)
  let τ := side σ a i j p b
  have pr : phi11 τ = phi11 σ - 4 := by
    change phi11 σ - phi11 τ = 4 at hb;omega
  have face := Face.cut h.inst h.free (boolLinear_pair114 (a i) (a j)) h.pivot h.odd hc
  refine ⟨τ,b,?_⟩
  by_cases hj : a j ∈ τ.Re
  · right
    have swap : xor11 (a j) (a i) = xor11 (a i) (a j) := by funext x;exact Bool.xor_comm _ _
    refine ⟨by rw [swap];exact face,h.pair.right,h.pair.left,h.pivot,h.different.symm,
      by rw [swap],pr,?_⟩
    intro hi
    exact h.pair.ne h.pivot h.odd ((same_of_col face.sub.inst (h.pair.equal h.pivot h.odd)).name
      face.sub.inst (hc.normal.realSub _ hi) (hc.normal.realSub _ hj))
  exact .inl ⟨face,h.pair.left,h.pair.right,h.pivot,h.different,rfl,pr,hj⟩

#print axioms BranchRow.restrict
#print axioms BranchRow.exact

end KnuthNet
