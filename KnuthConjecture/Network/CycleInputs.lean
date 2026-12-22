import KnuthConjecture.Network.AsymTest
import KnuthConjecture.Network.FormulaLabels

set_option autoImplicit false

/-! # The external part of a critical cube -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch TableSearch.Variation KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {U : List Nat} {o : Nat}
  {D : Domain} {G : Program} {v : Values}
  {x y : Bits}

theorem Chain.same_operands (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ U, v x i = v y i) :
    ∀ g ∈ G, v x g.a = v y g.a ∧ v x g.b = v y g.b := by
  induction G generalizing U with
  | nil => simp
  | cons g G ih =>
    have ha : wire v g.a x = wire v g.a y := hi _ h.1
    have hb : wire v g.b x = wire v g.b y := hi _ h.2.1
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨ha,hb⟩
    apply ih h.2.2.2 hs.tail _ _ hr
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hg := hs.head
      unfold Box.ok Op at hg
      split at hg
      · obtain ⟨_,_,hop⟩ := hg
        exact hop.agree hx hy (by rw [ha,hb])
      exact hg.agree hx hy (by rw [ha,hb])
    exact hi i hm

namespace Equality

/-- In a critical chart without a labelling, the ordinary program
    requires at least one gate per dimension. With one fewer it would
    be a formula on an affine basis, whose period gives a labelling. -/
theorem external_gates (h : Equality σ n a) (hn : ¬Symmetry σ n a)
    (hb : Balanced σ) (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length)
    (hm : 0 < σ.Re.length) : σ.Fp.length ≤ n.G.length := by
  obtain ⟨U, act, sub⟩ := active_part h.opt (nonconstant h.inst (by have := h.large; omega))
  have aff (i) (hi : i ∈ U) := h.opt.affine _ (sub i hi)
  have hx := base σ
  have ker (_ : Balanced σ) (w : Bits) (hw : Shift σ w)
      (fix : ∀ i ∈ U, n.v σ.x0 i = n.v (xorDir σ.x0 w) i) : w = fun _ => false := by
    apply Classical.byContradiction
    intro ne
    have hy := dom_translate hx hw
    exact hn ⟨w, hw, ne, _, h.fit.run.labels hx hy
      (fun r hr _ => act.chain.same_operands act.sound hx hy fix _ hr), h.reads.delta hw hx⟩
  obtain ⟨dim, shifts⟩ := act.basis h.inst ker hk aff
  have len := act.length
  apply Nat.le_of_not_gt
  intro small
  have full : Formula.FreeInputs σ n.v U := by
    intro d
    obtain ⟨w, hw, eq⟩ := shifts (by omega) (fun i => xor (n.v σ.x0 i) (d i))
    exact ⟨_, dom_translate hx hw, fun i hi => Bool.xor_right_inj.mp (eq i hi _ hx)⟩
  obtain ⟨z, hz, flip⟩ := balanced_flip h.fit.inst hb
  have ne : z ≠ fun _ => false := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hm)
    intro eq
    have := flip i hi
    simp [eq] at this
  have out : Moves σ z (target σ) false := fun x _ =>
    by rw [← flip_target h.fit.inst hb x flip, Bool.xor_self]
  have inputs (i) (hi : i ∈ U) : ∃ b, Moves σ z (wire n.v i) b := by
    obtain ⟨l, hl, hs⟩ := aff i hi
    refine ⟨l z, fun x hu => (hs.diff hu (dom_translate hu hz)).trans ?_⟩
    rw [hl.map_xor]
    simp
  have labels := Formula.labels act (by omega) full hz out inputs
  refine hn ⟨z, hz, ne, _, h.fit.run.labels hx (dom_translate hx hz) ?_, h.reads.delta hz hx⟩
  intro g hg hc
  obtain ⟨ha, he⟩ := labels g hg hc
  exact ⟨bxor_false145 (ha _ hx), bxor_false145 (he _ hx)⟩

end Equality

#print axioms Equality.external_gates

end KnuthNet
