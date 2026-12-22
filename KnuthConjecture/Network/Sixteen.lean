import KnuthConjecture.Network.ShortFace
import KnuthConjecture.Network.BlockedFace

set_option autoImplicit false

/-! # Blocking at potentials sixteen and eighteen -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {q i j p : Nat} {b d : Bool}

/-- If one phase is exceptional, no zero group on the parallel phase
    can be free. Forgetting one such group raises the potential by six. -/
theorem Exceptional.parallel_accepts (e : Exceptional ρ) (hr : Inst37 ρ)
    (ht : Inst11 τ) (hs : ρ.S = τ.S) (hd : ρ.Fp.length = τ.Fp.length)
    (hu : chartDirs ρ.Fp ρ.dir = chartDirs τ.Fp τ.dir) (hp : 10 ≤ phi11 τ) :
    τ.Accepting := by
  by_cases he : ∀ i ∈ τ.S, i ∈ τ.Re
  · have := nodup_length_le145 _ _ ht.pre.Snodup he
    have := nodup_length_le145 _ _ ht.pre.Renodup ht.pre.realSub
    have := nodup_length_le145 _ _ hr.normal.Renodup hr.normal.realSub
    have := hr.noAux
    have := congrArg List.length hs
    have := e.rank
    have := e.length
    apply ht.accepts
    unfold phi11 aux145 at *
    omega
  obtain ⟨i, hi, hne, _⟩ := preferred_aux he
  obtain ⟨_, hw, hc, h⟩ := witness τ.sign τ.r τ.Re
  rcases KnuthChart.forget ht hi hne hw hc h with
    ⟨z, hz, hz', hf⟩ | ⟨κ, hk, hs', hm, hl, hx, hsign, ha, ho⟩
  · exact (e.no_unit hr (z := z) (by unfold Shift; rw [hu]; exact hz) (hs.symm ▸ hi) hz'
      (fun k h => hf k (hs ▸ h))).elim
  have hh : 10 < phi11 κ := by
    have sub : ∀ k ∈ τ.Re, k ∈ τ.S.erase i := fun k h =>
      (List.mem_erase_of_ne (fun eq : k = i => hne (eq ▸ h))).mpr (ht.pre.realSub _ h)
    have := nodup_length_le145 _ _ ht.pre.Renodup sub
    have := List.length_pos_of_mem hi
    unfold phi11 aux145 at hp ⊢
    rw [hl, hm, hs', List.length_erase_of_mem hi]
    rw [List.length_erase_of_mem hi] at *
    omega
  obtain ⟨x, hdom, hx'⟩ := (accepts_point hk).mp (hk.accepts hh)
  unfold State145.Dom at hdom
  rw [hx] at hdom
  rw [target, hsign, ha, hm] at hx'
  exact (accepts_point ht).mpr ⟨x, (ho _ _).mp hdom, hx'⟩

theorem Primary.cheap_sixteen (h : Primary σ n q i p) (ih : Below Lower σ)
    (hd : σ.Fp.length = 5) (hv : n.price ≤ 9)
    (hp : 14 ≤ phi11 (cut11 σ (input11 i) p b)) :
    let τ := cut11 σ (input11 i) p b
    Inst37 τ ∧ Exceptional τ := by
  intro τ
  obtain ⟨m, _, hm, _, _, he⟩ := h.restrict b (by omega)
  have hc : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ h.input)
  have hl := cut_dim11 (input11 i) h.pivot b
  have hi := clean_four hm.inst hp (by omega)
  exact ⟨hi, ih.seven (τ := cut11 σ (input11 i) p b) hm hp (by omega) (by omega) hi⟩

theorem Primary.accepts_sixteen (h : Primary σ n q i p) (ih : Below Lower σ)
    (hp : phi11 σ = 16) (hd : σ.Fp.length = 5) (hv : n.price ≤ 9) (b : Bool) :
    (cut11 σ (input11 i) p b).Accepting := by
  have hc := inst11_of_inst37 h.inst
  have ht := cut_inst11 hc (input11 i) h.pivot b
  by_cases hi : 10 < phi11 (cut11 σ (input11 i) p b)
  · exact ht.accepts hi
  have hav := cost_input11 hc (h.inst.normal.realSub _ h.real) h.pivot h.odd b
  rw [ite_eq_left h.real] at hav
  unfold cost11 at hav
  obtain ⟨hr, e⟩ := h.cheap_sixteen ih hd hv (b := !b) (by omega)
  have := e.phi hr
  exact e.parallel_accepts hr ht rfl rfl rfl (by omega)

#print axioms Primary.accepts_sixteen

/-- The more expensive face must be the blocking face. At potential
    eighteen even the exceptional price there has been ruled out. -/
theorem Blocks.opposite (hf : Blocks σ n a i j b) (ha : Reads σ n a)
    (hs : Spans σ n a) (hd : n.X.length = σ.Fp.length) (h : Primary σ n i (a i) p)
    (hj : j ∈ n.X) (hne : i ≠ j) (ih : Below Lower σ)
    (hp : phi11 σ = 16 ∨ phi11 σ = 18) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (hv : (n.price : Int) + 7 ≤ phi11 σ) :
    let ρ := cut11 σ (input11 (a i)) p (!b)
    phi11 σ = 16 ∧ Inst37 ρ ∧ Exceptional ρ := by
  intro ρ
  let τ := cut11 σ (input11 (a i)) p b
  have hc := inst11_of_inst37 h.inst
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, h.inst.noAux]; simp
  have hav := cost_input11 hc (h.inst.normal.realSub _ h.real) h.pivot h.odd b
  rw [ite_eq_left h.real] at hav
  have he := cost_even11 σ (input11 (a i)) p b
  change (phi11 σ - phi11 τ) % 2 = 0 at he
  change phi11 σ - phi11 τ + (phi11 σ - phi11 ρ) ≤ 8 at hav
  have hl : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot b
  have hl' : ρ.Fp.length = τ.Fp.length := rfl
  have he' : (phi11 σ - phi11 ρ) % 2 = 0 := cost_even11 σ (input11 (a i)) p (!b)
  have cheap : phi11 ρ ≤ 14 := by
    apply Int.le_of_not_gt
    intro hg
    obtain ⟨_, _, hm, _, _, hprice⟩ := h.restrict (!b) (by change 10 < phi11 ρ; omega)
    have hc : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used _ h.input)
    have := ih.large (τ := ρ) hm hg (by omega)
    omega
  by_cases hg : 10 < phi11 τ
  · obtain ⟨m, hm, hprice⟩ := hf.save ha hs hd h hj hne hg
    change Fit τ m at hm
    have := ih.bound hm (hm.inst.accepts hg) (by omega) (by omega)
    exact (h.not_seven ih (by omega) (by omega) hm (by omega) (by change phi11 τ = 14; omega)
      (by change phi11 ρ = 14; omega)).elim
  exact ⟨by omega, h.cheap_sixteen ih (by omega) (by omega) (by change 14 ≤ phi11 ρ; omega)⟩

/-- On the opposite phase only one point accepts. From any accepting
    point we can first set j to its blocking value and then move i to
    this phase, leaving every third read unchanged. -/
theorem Blocks.force_third (hf : Blocks σ n a i j b) (hg : Blocks σ n a j i d)
    (hs : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (h : Primary σ n i (a i) p) (hj : j ∈ n.X) (hne : i ≠ j)
    (e : Exceptional (cut11 σ (input11 (a i)) p (!b))) (hq : q ∈ n.X)
    (hqi : q ≠ i) (hqj : q ≠ j) :
    ∃ c, ∀ x, σ.Dom x → target σ x = true → x (a q) = c := by
  let ρ := cut11 σ (input11 (a i)) p (!b)
  have hc := inst11_of_inst37 h.inst
  have hl := coordinateEvaluation_boolLinear (a i)
  have sub : Sub σ ρ := X11.netCutSub hc hl h.pivot h.odd (!b)
  have step (x) (hx : σ.Dom x) (ht : target σ x = true) :
      ∃ y, σ.Dom y ∧ target σ y = true ∧ y (a i) = !b ∧ x (a q) = y (a q) := by
    by_cases he : x (a i) = !b
    · exact ⟨x, hx, ht, he, rfl⟩
    have hb : x (a i) = b := by simpa using Bool.eq_not_of_ne he
    obtain ⟨z, hz, hz'⟩ := hs.realize hd (fun k => if k = j then d else x (a k))
    obtain ⟨y, hy, hy'⟩ := hs.realize hd (fun k => if k = i then !b else z (a k))
    have hjz : z (a j) = d := by simp [hz' _ hj]
    have hi' := h.input
    have ez := hf x hx z hz hb (by simp [hz' _ hi', hne, hb])
      (fun k hk _ hkj => by simp [hz' _ hk, hkj])
    have ey := hg z hz y hy hjz (by simp [hy' _ hj, hne.symm, hjz])
      (fun k hk _ hki => by simp [hy' _ hk, hki])
    exact ⟨y, hy, ey.symm.trans (ez.symm.trans ht), by simp [hy' _ hi'],
      by simp [hy' _ hq, hz' _ hq, hqi, hqj]⟩
  have move (x) (hx : σ.Dom x) (ht : target σ x = true) :
      ∃ y, ρ.Dom y ∧ target ρ y = true ∧ x (a q) = y (a q) := by
    obtain ⟨y, hy, ht', he, hh⟩ := step x hx ht
    have hy' : ρ.Dom y := (cut_dom11 hc hl h.pivot h.odd (!b) y).mpr ⟨hy, he⟩
    exact ⟨y, hy', (restriction_of_sub hc sub y hy').2.trans ht', hh⟩
  obtain ⟨v, hv, ht⟩ := (accepts_point hc).mp h.inst.accepting
  obtain ⟨y, hy, hy', _⟩ := move v hv ht
  refine ⟨y (a q), ?_⟩
  intro x hx ht
  obtain ⟨z, hz, hz', he⟩ := move x hx ht
  exact he.trans (congrArg (fun t : Bits => t (a q)) (e.unique z hz hz' y hy hy'))

#print axioms Blocks.opposite
#print axioms Blocks.force_third

theorem lower_short_three (hi : Inst37 σ) (ih : Below Lower σ)
    (hp : phi11 σ = 16 ∨ phi11 σ = 18) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    Lower σ := by
  intro t ht
  left
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨n, a, ho, hb, ha, hs, hv, _⟩ := ht.deficit_rank hi ih (by omega) (by omega)
  have := ho.run.surplus hb
  have := hs.length
  have := phi_le ht.inst
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, hi.noAux]; simp
  have hd : n.X.length = σ.Fp.length := by omega
  obtain ⟨i, hi', j, hj, hne, ⟨b, hf⟩, ⟨_, hg⟩⟩ := hs.blocked_pair hi ha ho hb hd
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, h⟩ := ha.primary hi ho hb hi'
  obtain ⟨h16, _, e⟩ := hf.opposite ha hs hd h hj hne ih hp hk (by omega)
  obtain ⟨q, hq, hqi, hqj⟩ := third_name ho.run.lin.inputs (by omega) i j
  obtain ⟨c, hc⟩ := hf.force_third hg hs hd h hj hne e hq hqi hqj
  obtain ⟨p, g⟩ := ha.primary hi ho hb hq
  have hl := coordinateEvaluation_boolLinear (a q)
  have cut := X11.netCutSub ht.inst hl g.pivot g.odd (!c)
  obtain ⟨x, hx, ht'⟩ := (accepts_point cut.inst).mp
    (g.accepts_sixteen ih h16 (by omega) (by omega) (!c))
  obtain ⟨hx', he⟩ := restriction_of_sub ht.inst cut x hx
  have bit : x (a q) = !c := ((cut_dom11 ht.inst hl g.pivot g.odd (!c) x).mp hx).2
  have := (hc x hx' (he.symm.trans ht')).symm.trans bit
  simp at this

theorem lower_sixteen (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 16) :
    Lower σ := by
  have eq := hp
  rw [phi11, hi.noAux] at eq
  have := phi_le (inst11_of_inst37 hi)
  by_cases hf : σ.Fp.length = 4
  · exact (four_independent hi hf (by omega)).1
  by_cases hl : σ.Fp.length = 5
  · exact lower_short_three hi ih (.inl hp) (by omega)
  intro n hn
  left
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hn.deficit_rank hi ih (by omega) (by omega)
  omega

#print axioms lower_short_three
#print axioms lower_sixteen

end KnuthNet
