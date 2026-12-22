import KnuthConjecture.Network.SignFaces

set_option autoImplicit false

/-! # Rank of the reads below the proposed bound

At potential fourteen a restriction with no loss of potential might
lead to the exceptional five signs. Its four independent reads would
then force a rejecting face already in the original problem.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q i p : Nat}

theorem Primary.cost_fourteen (h : Primary σ n q i p) (ih : Below Lower σ)
    (hp : phi11 σ = 14) (hv : n.price ≤ 7) (b : Bool) :
    cost11 σ (input11 i) p b = 4 := by
  have hd : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ h.input)
  have hc := inst11_of_inst37 h.inst
  have lo (d : Bool) : 4 ≤ cost11 σ (input11 i) p d := by
    have he := cost_even11 σ (input11 i) p d
    unfold cost11 at he ⊢
    apply Int.le_of_not_gt
    intro hn
    obtain ⟨m, _, hm, _, _, hl⟩ := h.restrict d (by omega)
    have hu := ih.bound hm (hm.inst.accepts (by omega)) (by omega)
      (Nat.le_of_eq (cut_dim11 _ h.pivot d))
    omega
  have hav := cost_input11 hc (h.inst.normal.realSub i h.real) h.pivot h.odd b
  rw [ite_eq_left h.real] at hav
  have := lo b
  have := lo (!b)
  omega

/-- At least one phase accepts. Equal prices and identical lists of
    representatives force the opposite phase to be clean as well. -/
theorem Primary.isolated_fourteen (h : Primary σ n q i p) (ih : Below Lower σ)
    (hp : phi11 σ = 14) (hv : n.price ≤ 7) : Isolated σ i := by
  have hi := inst11_of_inst37 h.inst
  have hl := coordinateEvaluation_boolLinear i
  obtain ⟨x, hx, ht⟩ := (accepts_point hi).mp h.inst.accepting
  let b := x i
  let C := fun d => cut11 σ (input11 i) p d
  have hs (d) : Sub σ (C d) := X11.netCutSub hi hl h.pivot h.odd d
  have hx' : (C b).Dom x := (cut_dom11 hi hl h.pivot h.odd b x).mpr ⟨hx, rfl⟩
  have ha := (accepts_point (hs b).inst).mpr ⟨x, hx',
    (restriction_of_sub hi (hs b) x hx').2.trans ht⟩
  have hsub : ∀ j ∈ (C b).S, j ∈ (C b).Re := h.no_zero_on ih
    (by omega) (by omega) (by omega) (h.cost_fourteen ih hp hv) b ha
  have hlen := nodup_length_le145 _ _ (hs b).inst.pre.Snodup hsub
  have clean (d) : ∀ j ∈ (C d).S, j ∈ (C d).Re := by
    apply mem_of_length145 _ _ (hs d).inst.pre.Renodup (hs d).inst.pre.realSub
    have hc : phi11 σ - phi11 (C b) = 4 := h.cost_fourteen ih hp hv b
    have hd : phi11 σ - phi11 (C d) = 4 := h.cost_fourteen ih hp hv d
    have es : (C b).S.length = (C d).S.length := rfl
    have ef : (C b).Fp.length = (C d).Fp.length := rfl
    have := nodup_length_le145 _ _ (hs b).inst.pre.Renodup (hs b).inst.pre.realSub
    unfold phi11 aux145 at hc hd
    omega
  intro j hj k hk
  apply Classical.byContradiction
  intro hn
  obtain ⟨hne, hz, hc⟩ := triangle_collision h.inst h.real h.pivot h.odd hj hk
    (fun t ht => Classical.byContradiction fun he => hn ⟨t, ht, he⟩)
  obtain ⟨d, hm, hr, _⟩ := cancelling_phase h.inst h.pivot hj hk hne hz hc
  exact hr (clean d _ hm)

#print axioms Primary.isolated_fourteen

end KnuthNet

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat}

theorem Reads.realize (ha : Reads σ n a) (hs : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (w : Nat → Bool) : ∃ x, σ.Dom x ∧ ∀ k ∈ n.X, n.v x k = w k := by
  have hex (k : Nat) : ∃ b, k ∈ n.X → ∀ x, σ.Dom x → n.v x k = xor b (x (a k)) := by
    by_cases hk : k ∈ n.X
    · obtain ⟨b, hb⟩ := (ha k hk).2.phase
      exact ⟨b, fun _ => hb⟩
    exact ⟨false, fun h => (hk h).elim⟩
  let c k := Classical.choose (hex k)
  obtain ⟨x, hx, hw⟩ := hs.realize hd (fun k => xor (c k) (w k))
  refine ⟨x, hx, ?_⟩
  intro k hk
  rw [Classical.choose_spec (hex k) hk x hx, hw k hk]
  simp [c]

/-- At the exceptional price the four input ports realize every word. -/
theorem Exceptional.realize (e : Exceptional τ) (hi : Inst37 τ)
    (hm : Fit τ n) (hb : Basic n) (hp : n.price = 7) (w : Nat → Bool) :
    ∃ x, τ.Dom x ∧ ∀ k ∈ n.X, n.v x k = w k := by
  have hq := e.phi hi
  have hl := e.rank
  have hk : τ.Re.length + 3 ≤ 2 * τ.Fp.length := by rw [e.length, hl]; decide
  have ho := hm.opt_of_low (nonconstant hi (by omega)) (fun t ht => by
    have := ht.index hi (by omega) (.inl hk)
    omega)
  obtain ⟨a, ha⟩ := ho.src.reads
  have := hm.two_inputs hi (by omega)
  have hs := ha.span hm.run hi (by omega) (.inl hk)
  have := hm.run.surplus hb
  have := hs.length
  exact ha.realize hs (by omega) w

theorem Exceptional.forced (e : Exceptional τ) (hi : Inst37 τ)
    (hm : Fit τ n) (hb : Basic n) (hp : n.price = 7)
    (hu : Fit σ n) (hr : Restriction σ τ) (ha : Reads σ n a) {q : Nat} (hq : q ∈ n.X) :
    ∃ b, ∀ x, σ.Dom x → target σ x = true → x (a q) = b := by
  obtain ⟨x, hx, ht⟩ := (accepts_point hm.inst).mp hi.accepting
  refine ⟨x (a q), ?_⟩
  intro y hy he
  obtain ⟨z, hz, eq⟩ := e.realize hi hm hb hp (n.v y)
  have ez := hr z hz
  have ht' : target τ z = true := ez.2.trans ((hu.run.agree ez.1 hy eq).trans he)
  have hx' := (hr x hx).1
  have eq' := e.unique z hz ht' x hx ht
  subst z
  exact (ha q hq).2.symm.agree hy hx' (eq q hq).symm

/-- All counterexamples to the ordinary price bound, including the
    exceptional list, have full read rank. -/
theorem Reads.deficit_rank (ha : Reads σ n a) (hi : Inst37 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ih : Below Lower σ) (hp : 10 ≤ phi11 σ) (hv : (n.price : Int) + 7 ≤ phi11 σ) :
    Spans σ n a := by
  have hm := ho.fit (inst11_of_inst37 hi)
  apply Classical.byContradiction
  intro hn
  apply hn
  apply Uniform.span _ hi ho hb ha (by omega) hv
  apply ha.uniform_of_descent hi hm
  intro τ ht hac hd hr
  apply Int.lt_of_not_ge
  intro hge
  obtain ⟨ρ, hs, hρ, hg, hu⟩ := ht.clean hac (by omega)
  have hl := ih ρ hρ (Nat.lt_of_le_of_lt (sub_rank hs) hd) n hu
  rcases hl with h | ⟨e, h⟩
  · omega
  have he := e.phi hρ
  have h14 : phi11 σ = 14 := by omega
  have hc : Restriction σ ρ := by
    intro x hx
    obtain ⟨hx', hh⟩ := restriction_of_sub ht.inst hs x hx
    exact ⟨(hr x hx').1, hh.trans (hr x hx').2⟩
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos
    (show 0 < n.X.length by have := hm.two_inputs hi (by omega); omega)
  obtain ⟨b, hforce⟩ := e.forced hρ hu hb (by omega) hm hc ha hq
  obtain ⟨p, prim⟩ := ha.primary hi ho hb hq
  have iso := prim.isolated_fourteen ih h14 (by omega)
  apply hn (ha.span_of_rejecting hi hm (by omega) prim.real iso prim.pivot prim.odd (b := !b) ?_)
  intro acc
  have hl := coordinateEvaluation_boolLinear (a q)
  have sub := X11.netCutSub hm.inst hl prim.pivot prim.odd (!b)
  obtain ⟨x, hx, hx'⟩ := (accepts_point sub.inst).mp acc
  obtain ⟨hx0, eq⟩ := restriction_of_sub hm.inst sub x hx
  have bit : x (a q) = !b := ((cut_dom11 hm.inst hl prim.pivot prim.odd (!b) x).mp hx).2
  have := (hforce x hx0 (eq.symm.trans hx')).symm.trans bit
  simp at this

theorem Fit.deficit_rank (h : Fit σ n) (hi : Inst37 σ) (ih : Below Lower σ)
    (hp : 10 ≤ phi11 σ) (hv : (n.price : Int) + 7 ≤ phi11 σ) :
    ∃ m a, Opt σ.Dom (target σ) (Input σ) m ∧ Basic m ∧ Reads σ m a ∧ Spans σ m a ∧
      m.price ≤ n.price ∧ σ.Re.length + 3 ≤ 2 * σ.Fp.length := by
  obtain ⟨m, hm, hb, hl⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := hm.src.reads
  have hs := ha.deficit_rank hi hm.toOpt hb ih hp (by omega)
  have := hs.length
  have := hm.run.surplus hb
  exact ⟨m, a, hm.toOpt, hb, ha, hs, hl, by unfold phi11 at hv; omega⟩

theorem lower_ten (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 10) :
    Lower σ := by
  intro n hn
  left
  apply Int.le_of_not_gt
  intro hv
  obtain ⟨m, _, ho, hb, _, hs, hl, _⟩ := hn.deficit_rank hi ih (by omega) (by omega)
  have := phi_le hn.inst
  have := ho.run.surplus hb
  have := hs.length
  omega

#print axioms Reads.deficit_rank
#print axioms Fit.deficit_rank
#print axioms lower_ten

end KnuthNet
