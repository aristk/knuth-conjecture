import KnuthConjecture.Network.LinearMasks

set_option autoImplicit false

/-! # The linear part at each input of an AND gate

In the linear part we replace the output of each AND gate by zero.
If a translation fixes the linear parts of its two operands at every
AND, the difference at the answer is the linear part of the output.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {U W : List Nat} {G : Program} {o : Nat} {l : Nat → Sig}
  {D : Domain} {v : Values} {x y : Bits} {σ : State145} {n : Net} {a : Nat → Nat}

/-- Propagate a proposed difference at every wire. -/
theorem Chain.diff (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (w : Nat → Bool) (hw : ∀ i ∈ U, xor (v x i) (v y i) = w i)
    (hg : ∀ g ∈ G, w g.dst = xor (w g.a) (w g.b) ∧
      (g.conj = true → w g.a = false ∧ w g.b = false)) :
    xor (v x o) (v y o) = w o := by
  induction G generalizing U with
  | nil => exact hw _ h
  | cons g G ih =>
    refine ih h.2.2.2 hs.tail ?_ (fun _ hm => hg _ (List.mem_cons_of_mem _ hm))
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨eq, he⟩ := hg g List.mem_cons_self
      have hh := hs.head
      have ha := hw _ h.1
      have hb := hw _ h.2.1
      rw [eq]
      unfold Box.ok Op at hh
      split at hh
      · rename_i hc
        obtain ⟨e, f⟩ := he hc
        obtain ⟨_, _, hs⟩ := hh
        exact (hs.diff hx hy).trans (by simp [wire, bxor_false145 (ha.trans e),
          bxor_false145 (hb.trans f), e, f])
      exact (hh.diff hx hy).trans (by simp only [wire, xor_exchange (v x g.a) (v x g.b),
        ha, hb])
    exact hw _ hi

theorem Chain.parts (h : Chain U G o) (hl : ∀ i, BoolLinearForm (l i)) :
    ∃ b : Nat → Sig, (∀ i, BoolLinearForm (b i)) ∧ (∀ i ∈ U, b i = l i) ∧
      ∀ g ∈ G, b g.dst = if g.conj then fun _ => false else
        fun z => xor (b g.a z) (b g.b z) := by
  induction G generalizing U l with
  | nil => exact ⟨l, hl, fun _ _ => rfl, by simp⟩
  | cons g G ih =>
    let k : Sig := if g.conj then fun _ => false else fun z => xor (l g.a z) (l g.b z)
    have hk : BoolLinearForm k := by
      unfold k
      split
      · exact ⟨rfl, fun _ _ => rfl⟩
      exact linear_xor (hl _) (hl _)
    let m i := if i = g.dst then k else l i
    have hm (i) (hi : i ∈ U) : m i = l i :=
      ite_eq_right (show i ≠ g.dst from fun e => h.2.2.1 (e ▸ hi))
    obtain ⟨b, hb, he, hg⟩ := ih h.2.2.2 (l := m) (by
      intro i; unfold m; split; exact hk; exact hl _)
    have hh (i) (hi : i ∈ U) := (he i (List.mem_cons_of_mem _ hi)).trans (hm i hi)
    refine ⟨b, hb, hh, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [he _ List.mem_cons_self, hh _ h.1, hh _ h.2.1]
      exact ite_eq_left rfl
    exact hg _ hu

def CoversAnd (G : Program) (W : List Nat) : Prop :=
  ∀ g ∈ G, g.conj = true → g.a ∈ W ∧ g.b ∈ W

def Anti (σ : State145) : Prop :=
  ∃ z, Shift σ z ∧ ∀ x, σ.Dom x → xor (target σ x) (target σ (xorDir x z)) = true

theorem Reads.output_diff (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n) (hy : n.Y = [])
    {z : Bits} (hz : Shift σ z) (hx : σ.Dom x) (w : Nat → Bool)
    (hw : ∀ i ∈ n.X, w i = z (a i))
    (hg : ∀ g ∈ n.G, w g.dst = xor (w g.a) (w g.b) ∧
      (g.conj = true → w g.a = false ∧ w g.b = false)) :
    xor (target σ x) (target σ (xorDir x z)) = w n.o := by
  have hx' := dom_translate hx hz
  rw [hr.result.diff hx hx']
  apply hr.chain.diff hr.sound hx hx' _ _ hg
  intro i hi
  simp only [Net.U, hy, List.append_nil] at hi
  exact ((ha i hi).2.diff hx hx').trans (by simp [coord, xorDir, hw i hi])

theorem Reads.and_masks (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hy : n.Y = []) (hc : CoversAnd n.G W) :
    ∃ b : Nat → Sig, (∀ i ∈ n.X, b i = coord (a i)) ∧
      Controls σ (b n.o :: W.map b) ∧ (¬Anti σ → Controls σ (W.map b)) := by
  have hx : n.U = n.X := by simp [Net.U, hy]
  obtain ⟨b, hb, he, hg⟩ := hr.chain.parts (l := fun i => coord (a i))
    (fun _ => coordinateEvaluation_boolLinear _)
  rw [hx] at he
  have hh (z) (hz : Shift σ z) (hf : ∀ s ∈ W.map b, s z = false) (x) (hx : σ.Dom x) :
      xor (target σ x) (target σ (xorDir x z)) = b n.o z := by
    refine ha.output_diff hr hy hz hx (fun i => b i z) (fun i hi => congrFun (he i hi) z) ?_
    intro g hm
    rw [hg g hm]
    split
    · rename_i h
      have hh := hc g hm h
      have ha' := hf _ (List.mem_map.mpr ⟨_, hh.1, rfl⟩)
      have hb' := hf _ (List.mem_map.mpr ⟨_, hh.2, rfl⟩)
      simp [ha', hb']
    · rename_i h; simp [h]
  have hl (s) (hs : s ∈ W.map b) : BoolLinearForm s := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact hb _
  refine ⟨b, he, ⟨?_, ?_⟩, fun hn => ⟨hl, ?_⟩⟩
  · intro l hl'
    rcases List.mem_cons.mp hl' with rfl | hm
    · exact hb _
    exact hl _ hm
  · intro z hz hf x hx
    exact bxor_false145 ((hh z hz (fun _ hi => hf _ (List.mem_cons_of_mem _ hi)) x hx).trans
      (hf _ List.mem_cons_self))
  intro z hz hf x hx
  have he := Bool.eq_false_iff.mpr (show b n.o z ≠ true from
    fun h => hn ⟨z, hz, fun y hy => (hh _ hz hf y hy).trans h⟩)
  exact bxor_false145 ((hh z hz hf x hx).trans he)

#print axioms Reads.and_masks

end KnuthNet
