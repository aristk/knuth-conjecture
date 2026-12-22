import KnuthConjecture.Network.FormulaShift

set_option autoImplicit false

/-! # Periods of a read-once formula

A formula lets us transmit the value of any leaf to the output by
fixing the other leaves. If a translation is a period, each AND gate
therefore sees both of its inputs fixed. Otherwise the translation
would collapse a pair that the formula distinguishes.
-/

namespace KnuthNet.Formula

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {s f g k : Sig} {v : Values} {z : Bits}
  {U R : List Nat} {i j r o : Nat} {G : Program} {a : Box} {b : Bool}

private theorem transmit (h : Op σ.Dom b f g k) :
    ∃ c d : Bool, ∀ x, σ.Dom x → g x = c → k x = xor d (f x) := by
  cases b
  · have eq : Same σ.Dom k (fun x => xor (f x) (g x)) := h
    obtain ⟨d, hd⟩ := eq.phase
    exact ⟨false, d, fun x hx he => by simp [hd _ hx, he]⟩
  obtain ⟨p, q, eq⟩ := h
  obtain ⟨d, hd⟩ := eq.phase
  refine ⟨!q, xor d p, fun x hx he => ?_⟩
  rw [hd _ hx, he, Bool.xor_assoc]
  simp

private theorem realize (h : Op σ.Dom b f g k) (t : Bool) :
    ∃ p q, ∀ x, σ.Dom x → f x = p → g x = q → k x = t := by
  obtain ⟨c, d, hd⟩ := transmit h
  exact ⟨xor d t, c, fun x hx he eq => by simp [hd _ hx eq, he]⟩

private def Observable (σ : State145) (v : Values) (s : Sig) (U : List Nat) (i : Nat) : Prop :=
  ∃ (d : Bits) (c : Bool), ∀ x, σ.Dom x → (∀ j ∈ U, j ≠ i → v x j = d j) →
    s x = xor c (v x i)

private theorem child (h : Op σ.Dom b (wire v i) (wire v j) (wire v r))
    (hj : j ∈ U) (hne : i ≠ j)
    (sub : ∀ l ∈ R, l ∈ U ∧ l ≠ i ∧ l ≠ j)
    (obs : Observable σ v s (r :: R) r) : Observable σ v s U i := by
  obtain ⟨d, c, hd⟩ := obs
  obtain ⟨e, t, ht⟩ := transmit h
  refine ⟨fun l => if l = j then e else d l, xor c t, fun x hx hw => ?_⟩
  have eq : v x r = xor t (v x i) :=
    ht x hx (by simpa [wire] using hw j hj hne.symm)
  rw [hd x hx, eq, Bool.xor_assoc]
  intro l hl lr
  obtain ⟨hU, ni, nj⟩ := sub l ((List.mem_cons.mp hl).resolve_left lr)
  simpa [nj] using hw l hU ni

/-- Sibling subtrees can be fixed independently. -/
private theorem observable (h : Active σ.Dom s U G v o) (len : U.length = G.length + 1) :
    ∀ i ∈ U, Observable σ v s U i := by
  induction G generalizing U with
  | nil =>
    intro i hi
    have e : i = o := List.mem_singleton.mp (h.used _ hi)
    subst i
    obtain ⟨b, hb⟩ := h.result.phase
    exact ⟨fun _ => false, b, fun x hx _ => hb x hx⟩
  | cons a G ih =>
    obtain ⟨R, hr, tail, le⟩ := contract h len
    have next := ih tail le
    have ne := h.different a List.mem_cons_self
    have op := h.sound.head
    have obs := next a.dst List.mem_cons_self
    intro i hi
    by_cases ha : i = a.a
    · subst i
      exact child op h.chain.2.1 ne (fun j => (hr j).mp) obs
    by_cases hb : i = a.b
    · subst i
      exact child op.swap h.chain.1 ne.symm
        (fun j hj => ((hr j).mp hj).imp_right And.symm) obs
    obtain ⟨d, c, hd⟩ := next i (List.mem_cons_of_mem _ ((hr i).mpr ⟨hi, ha, hb⟩))
    obtain ⟨p, q, eq⟩ := realize op (d a.dst)
    refine ⟨fun j => if j = a.a then p else if j = a.b then q else d j, c, ?_⟩
    intro x hx hw
    apply hd x hx
    intro j hj nj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact eq x hx (by simpa [wire] using hw a.a h.chain.1 (Ne.symm ha))
        (by simpa [wire, ne.symm] using hw a.b h.chain.2.1 (Ne.symm hb))
    obtain ⟨hu, na, nb⟩ := (hr j).mp hj
    simpa [na, nb] using hw j hu nj

def FreeInputs (σ : State145) (v : Values) (U : List Nat) : Prop :=
  ∀ d : Bits, ∃ x, σ.Dom x ∧ ∀ i ∈ U, v x i = d i

private def ChoosePair (σ : State145) (v : Values) (R : List Nat) (i j : Nat) : Prop :=
  ∀ (d : Bits) (p q : Bool), ∃ x, σ.Dom x ∧ v x i = p ∧ v x j = q ∧ ∀ k ∈ R, v x k = d k

private theorem choosePair (fr : FreeInputs σ v U) (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) (sub : ∀ l ∈ R, l ∈ U ∧ l ≠ i ∧ l ≠ j) :
    ChoosePair σ v R i j := by
  intro d p q
  obtain ⟨x, hx, hw⟩ := fr (fun k => if k = i then p else if k = j then q else d k)
  refine ⟨x, hx, by simp [hw _ hi], by simp [hw _ hj, ne.symm], ?_⟩
  intro k hk
  obtain ⟨hu, ni, nj⟩ := sub k hk
  simp [hw k hu, ni, nj]

private theorem next_free (ch : ChoosePair σ v R i j)
    (op : Op σ.Dom b (wire v i) (wire v j) (wire v r)) :
    FreeInputs σ v (r :: R) := by
  intro d
  obtain ⟨p, q, eq⟩ := realize op (d r)
  obtain ⟨x, hx, hp, hq, rest⟩ := ch d p q
  refine ⟨x, hx, fun k hk => ?_⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact eq x hx hp hq
  exact rest k hk

/-- If the left input changed, fix it at its enabling value and vary
    the right one. After the translation the left input blocks the AND. -/
private theorem freeze (h : Active σ.Dom s (r :: R) G v o)
    (len : (r :: R).length = G.length + 1) (ch : ChoosePair σ v R i j)
    (op : Op σ.Dom true (wire v i) (wire v j) (wire v r))
    (hz : Shift σ z) (out : Moves σ z s false)
    (move : Moves σ z (wire v i) b)
    (rest : ∀ l ∈ R, ∃ e, Moves σ z (wire v l) e) :
    Moves σ z (wire v i) false := by
  cases b
  · exact move
  exfalso
  obtain ⟨d, c, hd⟩ := observable h len r List.mem_cons_self
  obtain ⟨p, q, eq⟩ := op
  obtain ⟨x, hx, xi, xj, xl⟩ := ch d (!p) (!q)
  obtain ⟨y, hy, yi, yj, yl⟩ := ch d (!p) q
  have hx' := dom_translate hx hz
  have hy' := dom_translate hy hz
  have block (u) (hu : σ.Dom u) (he : v u i = !p) : v (xorDir u z) i = p := by
    have ne := bne_iff_ne.mp (move u hu)
    simp only [wire, he] at ne
    exact (Bool.eq_not_of_ne ne.symm).trans (Bool.not_not p)
  have he : s (xorDir x z) = s (xorDir y z) := by
    apply h.result.agree hx' hy'
    apply h.chain.agree h.sound hx' hy'
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact eq.agree hx' hy' (by simp [wire, block x hx xi, block y hy yi])
    obtain ⟨_, hm⟩ := rest k hk
    have := (hm x hx).trans (hm y hy).symm
    simp only [wire, xl k hk, yl k hk] at this
    exact Bool.xor_right_inj.mp this
  have same := (bxor_false145 (out x hx)).trans (he.trans (bxor_false145 (out y hy)).symm)
  rw [hd x hx (fun k hk nk => xl k ((List.mem_cons.mp hk).resolve_left nk)),
    hd y hy (fun k hk nk => yl k ((List.mem_cons.mp hk).resolve_left nk))] at same
  have diff := eq.diff hx hy
  simp [wire, Bool.xor_right_inj.mp same, xi, xj, yi, yj] at diff

/-- A period of a formula on independent inputs fixes every AND operand. -/
theorem labels (h : Active σ.Dom s U G v o) (len : U.length = G.length + 1)
    (fr : FreeInputs σ v U) (hz : Shift σ z) (out : Moves σ z s false)
    (inputs : ∀ i ∈ U, ∃ b, Moves σ z (wire v i) b) :
    ∀ a ∈ G, a.conj = true →
      Moves σ z (wire v a.a) false ∧ Moves σ z (wire v a.b) false := by
  induction G generalizing U with
  | nil => simp
  | cons a G ih =>
    obtain ⟨R, hr, tail, le⟩ := contract h len
    have ne := h.different a List.mem_cons_self
    have op := h.sound.head
    have ch := choosePair fr h.chain.1 h.chain.2.1 ne (fun j => (hr j).mp)
    have rest (l) (hl : l ∈ R) := inputs l ((hr l).mp hl).1
    obtain ⟨p, hp⟩ := inputs a.a h.chain.1
    obtain ⟨q, hq⟩ := inputs a.b h.chain.2.1
    have fixed (e : a.conj = true) :
        Moves σ z (wire v a.a) false ∧ Moves σ z (wire v a.b) false := by
      have conj : Op σ.Dom true (wire v a.a) (wire v a.b) (wire v a.dst) := by
        rw [← e]
        exact op
      have rev : ChoosePair σ v R a.b a.a :=
        choosePair fr h.chain.2.1 h.chain.1 ne.symm (fun j hj => ((hr j).mp hj).imp_right And.symm)
      exact ⟨freeze tail le ch conj hz out hp rest, freeze tail le rev conj.swap hz out hq rest⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fixed
    apply ih tail le (next_free ch op) _ g hg
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · cases e : a.conj
      · have mix : Op σ.Dom false (wire v a.a) (wire v a.b) (wire v a.dst) := by
          rw [← e]
          exact op
        exact ⟨_, (hp.mix hq).same hz mix⟩
      exact ⟨false, (fixed e).1.op (fixed e).2 hz op⟩
    exact rest i hi

#print axioms labels

end KnuthNet.Formula
