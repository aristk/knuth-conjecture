import KnuthConjecture.Network.AndMoment
import KnuthConjecture.Network.TableSearch

set_option autoImplicit false

/-! # A leaf of a read-once formula

Follow one input towards the root. AND gates preserve unateness up to
phase. At the first XOR the derivative loses the entire sibling subtree.
One of its leaves then gives a period of the derivative all the way to
the output. The leaves here can be an affine basis of a chart.
-/

namespace KnuthNet.Formula

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {f g k l s : Sig} {z w : Bits} {b : Bool}

def derivative (z : Bits) (f : Sig) : Sig := fun x => xor (f x) (f (xorDir x z))

/-- On every sensitive edge in direction z, the value is the same
    fixed phase of the distinguished leaf l. -/
def Unate (σ : State145) (z : Bits) (l f : Sig) : Prop :=
  ∃ a : Bool, ∀ x, σ.Dom x → derivative z f x = true → f x = xor a (l x)

theorem Unate.phase (h : Unate σ z l f) (hz : Shift σ z) (eq : Same σ.Dom k f) :
    Unate σ z l k := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc⟩ := eq.phase
  refine ⟨xor c a, fun x hx hd => ?_⟩
  have hh : derivative z k x = derivative z f x := eq.diff hx (dom_translate hx hz)
  rw [hc _ hx, ha _ hx (hh.symm.trans hd), Bool.xor_assoc]

private theorem at_xor (hz : Shift σ z) (hg : Moves σ z g false)
    (op : Op σ.Dom false f g k) {x : Bits} (hx : σ.Dom x) :
    derivative z k x = derivative z f x := by
  have eq : Same σ.Dom k (fun y => xor (f y) (g y)) := op
  unfold derivative
  rw [eq.diff hx (dom_translate hx hz), xor_exchange, hg x hx, Bool.xor_false]

private theorem at_and (hg : Moves σ z g false) (a c : Bool)
    {x : Bits} (hx : σ.Dom x) :
    derivative z (fun y => xor a (f y) && xor c (g y)) x =
      (xor c (g x) && derivative z f x) := by
  simp only [derivative]
  rw [← bxor_false145 (hg x hx), Bool.and_comm, Bool.and_comm _ (xor c (g x)),
    ← Bool.and_xor_distrib_left, xor_exchange, Bool.xor_self, Bool.false_xor]

theorem Unate.product (h : Unate σ z l f) (hz : Shift σ z) (hg : Moves σ z g false)
    (op : Op σ.Dom true f g k) : Unate σ z l k := by
  obtain ⟨a, c, eq⟩ := op
  obtain ⟨d, hd⟩ := h
  apply Unate.phase _ hz eq
  refine ⟨xor a d, fun x hx he => ?_⟩
  rw [at_and hg a c hx, Bool.and_eq_true] at he
  simp only
  rw [he.1, Bool.and_true, hd _ hx he.2, Bool.xor_assoc]

private theorem pass (hz : Shift σ z) (hw : Shift σ w) (hg : Moves σ z g false)
    (hm : Moves σ w g false) (op : Op σ.Dom b f g k)
    (h : Moves σ w (derivative z f) false) : Moves σ w (derivative z k) false := by
  intro x hx
  have hy := dom_translate hx hw
  cases b
  · rw [at_xor hz hg op hx, at_xor hz hg op hy, h _ hx]
  obtain ⟨a, c, eq⟩ := op
  have val (y) (hy' : σ.Dom y) : derivative z k y = (xor c (g y) && derivative z f y) :=
    (eq.diff hy' (dom_translate hy' hz)).trans (at_and hg a c hy')
  rw [val _ hx, val _ hy, bxor_false145 (hm x hx), bxor_false145 (h x hx), Bool.xor_self]

private theorem cancel (hz : Shift σ z) (hw : Shift σ w) (hg : Moves σ z g false)
    (hf : Moves σ w f false) (op : Op σ.Dom false f g k) :
    Moves σ w (derivative z k) false := by
  intro x hx
  have eq : xorDir (xorDir x w) z = xorDir (xorDir x z) w := by
    funext j
    exact Bool.xor_right_comm _ _ _
  rw [at_xor hz hg op hx, at_xor hz hg op (dom_translate hx hw)]
  unfold derivative
  rw [eq, bxor_false145 (hf x hx), bxor_false145 (hf _ (dom_translate hx hz)), Bool.xor_self]

variable {v : Values} {U R : List Nat} {p q r o : Nat} {W : Bits → Prop}
    {G : Program} {a : Box}

def Apart (σ : State145) (v : Values) (U : List Nat) (p : Nat) (z : Bits) : Prop :=
  ∀ i ∈ U, i ≠ p → Moves σ z (wire v i) false

/-- Each other subtree still has a leaf whose shift fixes all its
    neighbours. When the path crosses an XOR we retain one such shift. -/
private structure Path (σ : State145) (v : Values) (W : Bits → Prop)
    (l : Sig) (U : List Nat) (p : Nat) (z : Bits) : Prop where
  mem : p ∈ U
  still : Apart σ v U p z
  other : ∀ i ∈ U, i ≠ p → ∃ w, W w ∧ Shift σ w ∧ Apart σ v U i w
  mark : Unate σ z l (wire v p) ∨ ∃ w, W w ∧ Shift σ w ∧
    Apart σ v U p w ∧ Moves σ w (derivative z (wire v p)) false

private theorem Apart.join (h : Apart σ v U p z) (hz : Shift σ z)
    {i j : Nat} (op : Op σ.Dom b (wire v i) (wire v j) (wire v r))
    (hi : i ∈ U) (hj : j ∈ U) (ip : i ≠ p) (jp : j ≠ p)
    (sub : ∀ k ∈ R, k ∈ U) : Apart σ v (r :: R) p z := by
  intro k hk ne
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (h i hi ip).op (h j hj jp) hz op
  exact h k (sub _ hk) ne

private theorem Path.enter (h : Path σ v W l U p z) (hz : Shift σ z)
    (op : Op σ.Dom b (wire v p) (wire v q) (wire v r))
    (hq : q ∈ U) (ne : p ≠ q) (sub : ∀ i ∈ R, i ∈ U ∧ i ≠ p ∧ i ≠ q) :
    Path σ v W l (r :: R) r z := by
  have rest {i w} (hw : Apart σ v U i w) (hi : i = p ∨ i = q) : Apart σ v (r :: R) r w := by
    intro j hj nj
    have t := sub j ((List.mem_cons.mp hj).resolve_left nj)
    exact hw j t.1 (by rcases hi with rfl | rfl; exact t.2.1; exact t.2.2)
  refine ⟨List.mem_cons_self, rest h.still (.inl rfl), ?_, ?_⟩
  · intro j hj nj
    have t := sub j ((List.mem_cons.mp hj).resolve_left nj)
    obtain ⟨w, hw, sh, hj'⟩ := h.other j t.1 t.2.1
    exact ⟨w, hw, sh, hj'.join sh op h.mem hq (Ne.symm t.2.1) (Ne.symm t.2.2)
      (fun i hi => (sub i hi).1)⟩
  have fixed := h.still q hq (Ne.symm ne)
  rcases h.mark with hu | ⟨w, hw, sh, stop, md⟩
  · cases b
    · obtain ⟨w, hw, sh, other⟩ := h.other q hq (Ne.symm ne)
      exact .inr ⟨w, hw, sh, rest other (.inr rfl), cancel hz sh fixed (other p h.mem ne) op⟩
    exact .inl (hu.product hz fixed op)
  exact .inr ⟨w, hw, sh, rest stop (.inl rfl), pass hz sh fixed (stop q hq (Ne.symm ne)) op md⟩

private theorem Path.beside (h : Path σ v W l U p z) (hz : Shift σ z)
    {i j : Nat} (op : Op σ.Dom b (wire v i) (wire v j) (wire v r))
    (hi : i ∈ U) (hj : j ∈ U) (ip : i ≠ p) (jp : j ≠ p) (pr : p ∈ R)
    (sub : ∀ k ∈ R, k ∈ U ∧ k ≠ i ∧ k ≠ j) : Path σ v W l (r :: R) p z := by
  have inc : ∀ k ∈ R, k ∈ U := fun k hk => (sub k hk).1
  refine ⟨List.mem_cons_of_mem _ pr, h.still.join hz op hi hj ip jp inc, ?_, ?_⟩
  · intro k hk kp
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨w, hw, sh, away⟩ := h.other i hi ip
      refine ⟨w, hw, sh, ?_⟩
      intro q hq nq
      have hh := sub q ((List.mem_cons.mp hq).resolve_left nq)
      exact away q hh.1 hh.2.1
    obtain ⟨w, hw, sh, away⟩ := h.other k (inc k hk) kp
    exact ⟨w, hw, sh, away.join sh op hi hj (Ne.symm (sub k hk).2.1)
      (Ne.symm (sub k hk).2.2) inc⟩
  rcases h.mark with hu | ⟨w, hw, sh, stop, md⟩
  · exact .inl hu
  exact .inr ⟨w, hw, sh, stop.join sh op hi hj ip jp inc, md⟩

/-- With one fewer gate than leaves, each reference is used exactly
    once. The first gate replaces its two inputs by its output. -/
theorem contract {D : Domain} (h : Active D s U (a :: G) v o)
    (len : U.length = (a :: G).length + 1) :
    ∃ R, (∀ i, i ∈ R ↔ i ∈ U ∧ i ≠ a.a ∧ i ≠ a.b) ∧
      Active D s (a.dst :: R) G v o ∧ (a.dst :: R).length = G.length + 1 := by
  have pm : (U ++ ids (a :: G)).Perm (refs (a :: G) o) := by
    refine perm_of_nodup_subset145 _ _ (h.chain.names h.nd) ?_ ?_
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h.used i hi
      obtain ⟨g, hg, rfl⟩ := mem_ids.mp hi
      exact h.live _ hg
    rw [length_refs, List.length_append, ids, List.length_map, len]
    omega
  have nd := pm.nodup_iff.mp (h.chain.names h.nd)
  rw [refs, List.nodup_cons, List.nodup_cons] at nd
  let R := (U.erase a.a).erase a.b
  have sub (i) : i ∈ R ↔ i ∈ U ∧ i ≠ a.a ∧ i ≠ a.b := by
    rw [(h.nd.erase a.a).mem_erase_iff, h.nd.mem_erase_iff]
    exact ⟨fun t => ⟨t.2.2, t.2.1, t.1⟩, fun t => ⟨t.2.2, t.2.1, t.1⟩⟩
  have tc : Chain (a.dst :: R) G o := by
    apply h.chain.2.2.2.narrow (List.Sublist.cons_cons _ (List.erase_sublist.trans List.erase_sublist))
    intro i hi
    obtain ⟨hr, hm⟩ := mem_ports.mp hi
    rcases List.mem_cons.mp hm with rfl | hu
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ ((sub i).mpr ⟨hu, fun e => nd.1
      (List.mem_cons_of_mem _ (e ▸ hr)), fun e => nd.2.1 (e ▸ hr)⟩)
  have dn : a.dst ∉ R := fun hh => h.chain.2.2.1 ((sub _).mp hh).1
  refine ⟨R, sub, ⟨tc, h.sound.tail, h.result, h.live.tail h.chain, ?_,
    List.nodup_cons.mpr ⟨dn, (h.nd.erase _).erase _⟩,
    fun _ hg => h.different _ (List.mem_cons_of_mem _ hg)⟩, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.live.first h.chain
    obtain ⟨hu, na, nb⟩ := (sub i).mp hi
    exact (List.mem_cons.mp ((List.mem_cons.mp (h.used i hu)).resolve_left na)).resolve_left nb
  have hb : a.b ∈ U.erase a.a :=
    h.nd.mem_erase_iff.mpr ⟨Ne.symm (h.different a List.mem_cons_self), h.chain.2.1⟩
  rw [List.length_cons, List.length_erase_of_mem hb, List.length_erase_of_mem h.chain.1]
  rw [List.length_cons] at len
  omega

private theorem follow (h : Active σ.Dom s U G v o) (len : U.length = G.length + 1)
    (hz : Shift σ z) (hp : Path σ v W l U p z) :
    Unate σ z l s ∨ ∃ w, W w ∧ Shift σ w ∧ Moves σ w (derivative z s) false := by
  induction G generalizing U p with
  | nil =>
    have po : p = o := List.mem_singleton.mp (h.used p hp.mem)
    subst p
    rcases hp.mark with hu | ⟨w, hw, sh, _, md⟩
    · exact .inl (hu.phase hz h.result)
    right
    refine ⟨w, hw, sh, md.same sh (Same.of_eq ?_)⟩
    exact fun _ hx => h.result.diff hx (dom_translate hx hz)
  | cons a G ih =>
    obtain ⟨R, hr, tail, le⟩ := contract h len
    have ne := h.different a List.mem_cons_self
    by_cases pa : p = a.a
    · subst p
      exact ih tail le (hp.enter hz h.sound.head h.chain.2.1 ne (fun i => (hr i).mp))
    by_cases pb : p = a.b
    · subst p
      exact ih tail le (hp.enter hz h.sound.head.swap h.chain.1 (Ne.symm ne)
        (fun i hi => ((hr i).mp hi).imp_right And.symm))
    exact ih tail le (hp.beside hz h.sound.head h.chain.1 h.chain.2.1 (Ne.symm pa)
      (Ne.symm pb) ((hr p).mpr ⟨hp.mem, pa, pb⟩) (fun i => (hr i).mp))

theorem leaf (h : Active σ.Dom s U G v o) (len : U.length = G.length + 1)
    (hz : Shift σ z) (hp : p ∈ U) (same : Same σ.Dom (wire v p) l)
    (still : Apart σ v U p z)
    (other : ∀ i ∈ U, i ≠ p → ∃ w, W w ∧ Shift σ w ∧ Apart σ v U i w) :
    Unate σ z l s ∨ ∃ w, W w ∧ Shift σ w ∧ Moves σ w (derivative z s) false := by
  obtain ⟨b, hb⟩ := same.phase
  exact follow h len hz ⟨hp, still, other, .inl ⟨b, fun x hx _ => hb x hx⟩⟩

#print axioms leaf

end KnuthNet.Formula
