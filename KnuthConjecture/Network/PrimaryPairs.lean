import KnuthConjecture.Network.PairPhases

set_option autoImplicit false

/-! # At a read, at most one phase has cancelling pairs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Bool} {q i j p k : Nat}

theorem Primary.fixed (g : Primary σ n q i p) (b : Bool) :
    Fixed (cut11 σ (input11 i) p b).Dom (n.port q) := by
  have hc := inst11_of_inst37 g.inst
  have hl := coordinateEvaluation_boolLinear i
  exact (g.same.restrict (X11.netCutSub hc hl g.pivot g.odd b).dom).fixed
    ⟨b, fun x hx => ((cut_dom11 hc hl g.pivot g.odd b x).mp hx).2⟩

theorem Primary.clash (g : Primary σ n q i p) (b : Bool) :
    ¬DistinctInputs (cut11 σ (input11 i) p b).Dom n.v n.X :=
  fun h => h.varies _ g.input (g.fixed b)

namespace Equality

theorem span (h : Equality σ n a) : Spans σ n a :=
  (h.reads.separates_iff h.fit.inst).mp h.separates

theorem basis_inputs (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hd : n.X.length = σ.Fp.length) (b : Bool) :
    DistinctInputs (cut11 σ (input11 (a q)) p b).Dom n.v (n.X.erase q) := by
  let τ := cut11 σ (input11 (a q)) p b
  have hx (w : Nat → Bool) : ∃ x, τ.Dom x ∧ ∀ j ∈ n.X.erase q, x (a j) = w j := by
    obtain ⟨x, hx, hw⟩ := h.span.realize hd (fun j => if j = q then b else w j)
    refine ⟨x, (cut_dom11 h.fit.inst (coordinateEvaluation_boolLinear _) g.pivot g.odd _ _).mpr
      ⟨hx, by simp [hw q g.input]⟩, fun j hj => ?_⟩
    obtain ⟨hne, hj⟩ := h.opt.run.lin.inputs.mem_erase_iff.mp hj
    exact (hw j hj).trans (ite_eq_right hne)
  have hc (i) (hi : i ∈ n.X.erase q) : Same τ.Dom (n.port i) (coord (a i)) :=
    (h.reads i (List.mem_of_mem_erase hi)).2.restrict
      (X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) g.pivot g.odd b).dom
  obtain ⟨x, hm, he⟩ := hx (fun _ => false)
  constructor
  · intro j hj hf
    obtain ⟨y, hn, hh⟩ := hx (fun _ => true)
    have ht : x (a j) = y (a j) := ((hc j hj).symm.fixed hf).eq hm hn
    exact Bool.false_ne_true ((he _ hj).symm.trans (ht.trans (hh _ hj)))
  intro i hi j hj hs
  obtain ⟨y, hn, hh⟩ := hx (fun t => decide (t = j))
  have ht := ((hc _ hi).symm.trans (hs.trans (hc _ hj))).diff hm hn
  simpa [coord, he _ hi, he _ hj, hh _ hi, hh _ hj] using ht

theorem pair_unread (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hc : cost11 σ (input11 (a q)) p b ≤ 4)
    (hz : k ∈ pairZ145 (sect145 σ (input11 (a q)) p b))
    (hm : PairAt σ (input11 (a q)) i j) (hi : i ∈ n.X.map a) : j ∉ n.X.map a := by
  let l := input11 (a q)
  let τ := cut11 σ l p b
  have hl : BoolLinearForm l := coordinateEvaluation_boolLinear _
  have sub : Sub σ τ := X11.netCutSub h.fit.inst hl g.pivot g.odd b
  have ht : DistinctInputs τ.Dom n.v (n.X.erase q) := by
    rcases hroom with hp | hd
    · obtain ⟨hs, hn⟩ := (mem_cancel_iff h.inst g.pivot).mp hz
      have : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 l g.pivot b
      change phi11 σ - phi11 τ ≤ 4 at hc
      exact h.four_distinct sub (by omega) (by omega) (by omega) hs hn g.input (g.fixed b)
    exact h.basis_inputs g hd b
  have ne {i j} (hm : PairAt σ l i j) : i ≠ a q := by
    intro he
    have := hm.survives h.inst g.pivot g.odd
    rw [he, cut_zero11 g.odd] at this
    contradiction
  intro hj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  have hu' := (List.mem_erase_of_ne (show u ≠ q from fun e => ne hm (congrArg a e))).mpr hu
  have hv' := (List.mem_erase_of_ne (show v ≠ q from fun e => ne hm.swap (congrArg a e))).mpr hv
  have hs := same_of_col sub.inst (hm.equal g.pivot g.odd)
  have he := ht.unique _ hu' _ hv' (((h.reads _ hu).2.restrict sub.dom).trans
    (hs.trans ((h.reads _ hv).2.restrict sub.dom).symm))
  exact hm.ne g.pivot g.odd (congrArg a he)


theorem cancel_partner (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hq : 18 ≤ phi11 σ) (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hz : k ∈ pairZ145 (sect145 σ (input11 (a q)) p b))
    (hz' : j ∈ pairZ145 (sect145 σ (input11 (a q)) p (!b))) :
    ∃ i ∈ n.X.map a, ∃ u, u ∉ n.X.map a ∧
      PairAt σ (input11 (a q)) i u ∧ rep145 (sect145 σ (input11 (a q)) p b) i = k := by
  have hl : BoolLinearForm (input11 (a q)) := coordinateEvaluation_boolLinear _
  have ht := g.clash
  have hc : 2 < cost11 σ (input11 (a q)) p (!b) := by
    apply Int.lt_of_not_ge
    intro he
    rw [h.cheap hq hl g.pivot g.odd (ht _) he] at hz'
    contradiction
  have := cost_even11 σ (input11 (a q)) p (!b)
  have he := cost_input11 h.fit.inst (h.inst.normal.realSub _ g.real) g.pivot g.odd b
  rw [ite_eq_left g.real] at he
  obtain ⟨i, hi, hh⟩ := h.col_read hl g.pivot g.odd
    (h.cancel_read hq hl g.pivot g.odd ht hz hz')
  obtain ⟨u, hm, hu⟩ := PairAt.of_cancel h.inst g.odd hz (h.read_real hi) hh
  exact ⟨i, hi, u, h.pair_unread g hroom (by omega) hz hm hi, hm, hu⟩

/-- Two phases with cancellations would give four signs with
    negative product, split into a read and an unread pair. -/
theorem one_phase (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hq : 18 ≤ phi11 σ) (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hz : k ∈ pairZ145 (sect145 σ (input11 (a q)) p b)) :
    pairZ145 (sect145 σ (input11 (a q)) p (!b)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨i, hi, u, hu, hm, he⟩ := h.cancel_partner g hq hroom hz ht
  obtain ⟨j, hj, v, hv, hn, he'⟩ := h.cancel_partner g hq hroom ht (j := k)
    (by rwa [Bool.not_not])
  let l := input11 (a q)
  let x := (cut11 σ l p b).x0
  have hx : (cut11 σ l p b).Dom x := base _
  have h1 := (hm.cancels h.inst g.pivot g.odd hx).mp (by rwa [he])
  have h2 := (hn.other h.inst g.pivot g.odd (b := b)).mp (by rwa [he'])
  rw [hn.cancels h.inst g.pivot g.odd hx, Classical.not_not] at h2
  have ne : i ≠ j := by
    intro eq
    subst j
    have hh := (mem_cancel_iff h.inst g.pivot).mp hz
    have ht' := (mem_cancel_iff h.inst g.pivot).mp ht
    have eq : k = t := he.symm.trans he'
    exact ht'.2 (eq ▸ opposite_real h.inst g.pivot hh.1 hh.2)
  have hh : PairAt σ (xor11 i j) u v := by
    refine ⟨hm.right, hn.right, fun r hr => ?_⟩
    apply bxor_false145
    change xor (xor (σ.dir r u) (σ.dir r v)) (xor (σ.dir r i) (σ.dir r j)) = false
    rw [xor_exchange, hm.swap.sum r hr, hn.swap.sum r hr, Bool.xor_self]
  have sub := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) g.pivot g.odd b
  have eq := h.pair_phases hq hi hj ne hu hv hh (sub.dom _ hx)
  rw [h2] at eq
  exact h1 (by simpa using eq)

#print axioms one_phase


end Equality
end KnuthNet
