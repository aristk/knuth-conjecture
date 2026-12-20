import KnuthConjecture.Network.AuxRead
import KnuthConjecture.Network.FreeFork

set_option autoImplicit false

/-! # The common read basis on the two sides of a bottom XOR -/

namespace KnuthNet.Fork

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {g : Box} {G : Program}
  {p i : Nat} {b : Bool}

abbrev labels (σ : State145) (a : Nat → Nat) (g : Box) (p : Nat) :=
  rep145 (sect145 σ (line a g) p false) ∘ a

theorem kept (h : Fork σ n a g G p) : g.a ∈ n.X.erase g.b :=
  (List.mem_erase_of_ne h.ne).mpr h.left

theorem narrow (h : Fork σ n a g G p) (b : Bool) :
    ∃ m, Narrow σ (side σ a g p b) m (labels σ a g p) ∧ m.X = n.X.erase g.b ∧ m.v = n.v := by
  let τ := side σ a g p b
  let P := sect145 σ (line a g) p b
  obtain ⟨m,hm,hs,hx,hv,hy,hl,hd⟩ := h.reduced b
  have hc := (h.sub b).inst
  have dim := h.dim b
  obtain ⟨hq,hmin⟩ := h.pot b
  have rows : m.R = [] :=
    List.eq_nil_of_length_eq_zero (by simpa [hy] using hm.run.lin.square.size)
  refine ⟨m,⟨h.lowerIH,by omega,hmin,?_,hm,hs,?_,hd,hy⟩,hx,hv⟩
  · simp only [Net.price, Net.gates, rows, List.flatten_nil, List.length_nil]
    omega
  intro i hi
  have hi' := List.mem_of_mem_erase (hx ▸ hi : i ∈ n.X.erase g.b)
  have he := (h.reads _ hi').1
  have hz : zeroCol145 P.Fp P.dir (a i) = false := by
    obtain ⟨x,hx,he⟩ := h.span.realize h.dimensions.1 (fun _ => false)
    obtain ⟨y,hy,hf⟩ := h.span.realize h.dimensions.1 (fun _ => true)
    have ht := (show Shift σ (xorDir x y) from difference_direction hx hy).restrict h.fit.inst
      (boolLinear_pair114 (a g.a) (a g.b)) h.pivot h.odd b
      (by simp [xorDir,he _ h.left,he _ h.right,hf _ h.left,hf _ h.right])
    exact Bool.eq_false_iff.mpr fun hh => Bool.false_ne_true
      ((ht.zero_col (i := a i) hh).symm.trans (by simp [xorDir,he _ hi',hf _ hi']))
  change rep145 P (a i) ∈ τ.S ∧ Same τ.Dom (m.port i) (coord (rep145 P (a i)))
  refine ⟨rep_mem_reps145 P ((mem_nz145 P (a i)).mpr ⟨he,hz⟩),?_⟩
  rw [Net.port,hv]
  exact ((h.reads i hi').2.restrict (h.sub b).dom).trans
    (same_of_col hc (rep_colEq145 P he).2)

theorem cancellation (h : Fork σ n a g G p) :
    ∃ b, labels σ a g p g.a ∉ (side σ a g p b).Re := by
  have hi := real_of_mem h.inst (h.reads _ h.left).1
  have hj := real_of_mem h.inst (h.reads _ h.right).1
  have hne := fun e => h.ne (h.reads.injective h.opt h.varies h.left h.right e)
  obtain ⟨b,_,hz,_⟩ := cancelling_phase h.inst h.pivot hi hj hne
    (pair_survives h.inst hi hj h.different) (xor11_colEq h.different false)
  exact ⟨b,hz⟩

theorem separates_fixed (h : Fork σ n a g G p) (hs : Sub (side σ a g p b) ρ)
    (hf : Fixed ρ.Dom (n.port g.a)) (hx : m.X = remaining n g) (hv : m.v = n.v) :
    Separates ρ.Dom m := by
  intro x hx' y hy' he
  rw [hx,hv] at he
  apply h.applies (h.sub b) _ (hs.dom _ hx') _ (hs.dom _ hy')
  intro q hq
  by_cases e : q = g.a
  · subst q; exact hf.eq hx' hy'
  by_cases d : q = g.b
  · subst q; exact ((h.clash b).symm.restrict hs.dom).agree hx' hy' (hf.eq hx' hy')
  exact he _ ((List.mem_erase_of_ne e).mpr ((List.mem_erase_of_ne d).mpr hq))

#print axioms narrow

end KnuthNet.Fork
