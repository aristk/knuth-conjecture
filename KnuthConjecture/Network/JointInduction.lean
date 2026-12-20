import KnuthConjecture.Network.AllPrivate
import KnuthConjecture.Network.FiveIndependent
import KnuthConjecture.Network.Fourteen
import KnuthConjecture.Network.RankFive
import KnuthConjecture.Network.Fourth
import KnuthConjecture.Network.SixSigns
import KnuthConjecture.Network.Sixteen

set_option autoImplicit false

/-! # Joint rank induction for A and the triangle-free part of P

The two fields of Remaining are open proof obligations. The reduction
does not assume that the full equality classification has been proved.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- Conditions shared by the two large-potential steps. -/
structure Front (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  inst : Inst37 σ
  large : 20 ≤ phi11 σ
  triangleFree : TriangleFree σ
  lowerIH : Below Lower σ
  sharpIH : Below Sharp σ
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  minimal : ∀ t : Net, Fit σ t → t.price ≤ n.price → n.gates ≤ t.gates
  first : ∃ g G, n.G = g :: G ∧ g.conj = true

/-- All positions of a saturated primary are linear. -/
def Saturated (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) : Prop :=
  FourAt σ (a q) ∧ ∀ g ∈ n.G, g.a = q ∨ g.b = q → g.conj = false

theorem Front.degree (h : Front σ n a) (q : Nat) (hq : q ∈ n.X) :
    1 ≤ n.d q ∧ phi11 σ + n.d q ≤ (n.price : Int) + 9 ∧
    ((n.price : Int) + 9 ≤ phi11 σ + n.d q → Saturated σ n a q) := by
  obtain ⟨_, hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  exact ⟨List.count_pos_iff.mpr (h.basic.used _ hq), hp.degree h.lowerIH h.large,
    fun he => ⟨hp.four h.sharpIH h.large h.triangleFree he, hp.no_and h.lowerIH h.large he⟩⟩

/-- Both sections reach equality, both have a triangle, and the two
    rebuilt programs separate points with the same remaining names. -/
theorem Front.sections (h : Front σ n a) {q : Nat} (hq : q ∈ n.X)
    (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) :
    ∃ p ∈ σ.Fp, σ.dir p (a q) = true ∧ ∀ b : Bool, let τ := cut11 σ (input11 (a q)) p b
      Inst37 τ ∧ τ.Fp.length + 1 = σ.Fp.length ∧ phi11 τ = phi11 σ - 4 ∧ ¬TriangleFree τ ∧
      ∃ m f, Fit τ m ∧ Opt τ.Dom (target τ) (Input τ) m ∧ Rebuilt τ.Dom (target τ) n m f ∧
        m.X = n.X.erase q ∧ phi11 τ = (m.price : Int) + 6 ∧ bonus f n.G n.o = 0 ∧
        Separates τ.Dom m := by
  obtain ⟨p, prim⟩ := h.reads.primary h.inst h.opt h.basic hq
  have four := ((h.degree q hq).2.2 hd).1
  refine ⟨p, prim.pivot, prim.odd, ?_⟩
  intro b τ
  obtain ⟨_, hz, hc⟩ := primary_forms h.inst h.triangleFree prim.real prim.pivot prim.odd b
  have ht : Inst11 τ := cut_inst11 (inst11_of_inst37 h.inst) _ prim.pivot b
  change phi11 τ = phi11 σ - 4 at hc
  have hp := h.large
  have hi := inst37_of_inst11 ht (ht.accepts (by omega)) hz
  have hr : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ prim.pivot b
  obtain ⟨m, f, hm, ho, hb, hx, he, hl⟩ := prim.exact_section h.lowerIH hp hd b
  exact ⟨hi, hr, hc,
    fun hf => (primary_triangle h.inst h.triangleFree prim.real prim.pivot prim.odd b).mp hf four,
    m, f, hm, ho, hb, hx, he, hl, h.lowerIH.fullRank τ hi (by omega) m hm (by omega) he⟩

#print axioms Front.sections

/-- Even a violation of A cannot have more than one unit of slack. -/
theorem Violation.price (h : Violation σ n a) (hg : ∃ g G, n.G = g :: G ∧ g.conj = true) :
    phi11 σ = (n.price : Int) + 7 := by
  have hp := h.large
  have hv := h.bad
  obtain ⟨g, G, hg, hc⟩ := hg
  obtain ⟨i, hi, hd⟩ := h.repeated hg hc
  obtain ⟨_, hm⟩ := h.primary hi
  have := hm.degree h.below hp
  omega

#print axioms Violation.price

/-- The extra constraints specific to a violation of the lower bound. -/
structure BadFront (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Front σ n a where
  price : phi11 σ = (n.price : Int) + 7
  span : Spans σ n a
  index : σ.Re.length + 5 ≤ 2 * σ.Fp.length
  aux : ∀ g G, n.G = g :: G → g.conj = true → g.a ∈ n.Y ∨ g.b ∈ n.Y
  privateRow : ∀ r ∈ n.R, ∀ i ∈ privateInputs n.X n.R n.P r,
    ∀ j ∈ privateInputs n.X n.R n.P r, i = j

theorem BadFront.violation (h : BadFront σ n a) : Violation σ n a :=
  ⟨h.inst, h.opt, h.basic, h.reads, h.large, Int.le_of_eq h.price.symm, h.lowerIH⟩

theorem BadFront.degrees (h : BadFront σ n a) (q) (hq : q ∈ n.X) :
    n.d q = 1 ∨ n.d q = 2 ∧ Saturated σ n a q := by
  obtain ⟨hl, hu, hs⟩ := h.degree q hq
  have := h.price
  by_cases he : n.d q = 1
  · exact .inl he
  exact .inr ⟨by omega, hs (by omega)⟩

/-- Here the equality V = Q - 6 is exact because A has already been
    established at the current rank. -/
structure TightFront (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Front σ n a where
  lower : Lower σ
  unbalanced : ¬Balanced σ
  price : phi11 σ = (n.price : Int) + 6

theorem TightFront.spans (h : TightFront σ n a) : Spans σ n a :=
  h.reads.equality_rank h.inst (h.opt.fit (inst11_of_inst37 h.inst)) h.lower h.lowerIH
    (by have := h.large; omega) h.price

theorem TightFront.index (h : TightFront σ n a) : σ.Re.length + 4 ≤ 2 * σ.Fp.length := by
  have hp := h.large
  have hv := h.price
  have := h.spans.length
  have := h.opt.run.surplus h.basic
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, h.inst.noAux]; simp
  by_cases hk : σ.Re.length + 3 = 2 * σ.Fp.length
  · have := strict_three h.inst h.lower h.lowerIH (by omega) hk
      (fun _ hi => isolated_of_free h.triangleFree hi) n (h.opt.fit (inst11_of_inst37 h.inst))
    omega
  omega

theorem TightFront.degrees (h : TightFront σ n a) (q) (hq : q ∈ n.X) :
    1 ≤ n.d q ∧ n.d q ≤ 3 ∧ (n.d q = 3 → Saturated σ n a q) := by
  obtain ⟨hl, hu, hs⟩ := h.degree q hq
  have := h.price
  exact ⟨hl, by omega, fun _ => hs (by omega)⟩

/-- The remaining repeated primary sits on a four-term relation and
    its two direct uses are linear. -/
theorem BadFront.repeated (h : BadFront σ n a) :
    ∃ q ∈ n.X, n.d q = 2 ∧ Saturated σ n a q := by
  obtain ⟨g, G, hg, hc⟩ := h.first
  obtain ⟨q, hq, hd⟩ := h.violation.repeated hg hc
  exact ⟨q, hq, (h.degrees q hq).resolve_left (by omega)⟩

/-- An explicit description of a possible failure of A. -/
theorem lower_or_front (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ip : Below Sharp σ) :
    Lower σ ∨ ∃ n a, BadFront σ n a := by
  apply Classical.or_iff_not_imp_right.mpr
  intro h t ht
  left
  apply Int.le_of_not_gt
  intro hn
  obtain ⟨n, ho, hb, hc, hm, hf⟩ := front_exists hi (by omega) ht
  obtain ⟨a, ha⟩ := ho.src.reads
  have v : Violation σ n a := ⟨hi, ho, hb, ha, hp, by omega, ih⟩
  exact h ⟨n, a, ⟨hi, hp, v.triangleFree, ih, ip, ho, hb, ha, hm, hf⟩, v.price hf, v.span,
    v.index_five, fun _ _ => v.front_aux, fun _ hr _ hs _ ht => v.no_private_row hr hs ht⟩

/-- With no four-term relation the large lower-bound step is complete. -/
theorem lower_without_four (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ip : Below Sharp σ) (hf : ∀ i ∈ σ.Re, ¬FourAt σ i) : Lower σ := by
  rcases lower_or_front hi hp ih ip with h | ⟨n, a, h⟩
  · exact h
  obtain ⟨q, hq, _, hs⟩ := h.repeated
  exact (hf _ (real_of_mem hi (h.reads q hq).1) hs.1).elim

/-- On an independent cube, a four-term dependence cannot occur. -/
theorem lower_independent (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ip : Below Sharp σ) (hl : σ.Re.length = σ.Fp.length) : Lower σ := by
  apply lower_without_four hi hp ih ip
  have hs : σ.S.length ≤ σ.Fp.length := by
    have := hi.noAux
    unfold aux145 at this
    omega
  have mem := mem_of_length145 _ _ hi.normal.chart.nodup hi.normal.pivotsSub hs
  intro i hi' h
  obtain ⟨j, hj, k, hk, t, ht, he⟩ := h
  have hu := mem i (hi.normal.realSub i hi')
  have vanish (u) (hm : u ∈ σ.S.erase i) : σ.dir i u = false := by
    obtain ⟨hne, hu'⟩ := (List.Nodup.mem_erase_iff hi.normal.Snodup).mp hm
    simp [hi.normal.chart.coordinate i hu _ (mem _ hu'), unitDir, hne]
  have := he i hu
  simp [vanish j hj, vanish k hk, vanish t ht, hi.normal.chart.coordinate i hu i hu, unitDir] at this

#print axioms lower_independent
#print axioms lower_or_front
#print axioms lower_without_four

/-- The full induction step for A below potential twenty. -/
theorem lower_short (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ < 20) :
    Lower σ := by
  by_cases h : phi11 σ < 16
  · exact lower_below_sixteen hi ih h
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, hi.noAux]; simp
  by_cases h16 : phi11 σ = 16
  · exact lower_sixteen hi ih h16
  have h18 : phi11 σ = 18 := by omega
  have := phi_le (inst11_of_inst37 hi)
  by_cases hf : σ.Fp.length = 5
  · exact (six_signs hi hf (by omega)).1
  by_cases hg : σ.Fp.length = 6
  · exact lower_short_three hi ih (.inr h18) (by omega)
  intro n hn
  left
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hn.deficit_rank hi ih (by omega) (by omega)
  omega

theorem sharp_short (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ < 20) :
    Sharp σ := by
  intro h16 ht hu n hn
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, hi.noAux]; simp
  have := phi_le hn.inst
  by_cases hf : σ.Fp.length = 4
  · exact (four_independent hi hf (by omega)).2 h16 ht hu n hn
  by_cases hg : σ.Fp.length = 5
  · by_cases hm : σ.Re.length = 6
    · exact (six_signs hi hg hm).2 h16 ht hu n hn
    exact seven_signs hi hg (by omega) h16 ht hu n hn
  have hl := lower_short hi ih hp
  by_cases h : σ.Fp.length = 6 ∧ phi11 σ = 18
  · exact strict_three hi hl ih (by omega) (by omega)
      (fun _ hi' => isolated_of_free ht hi') n hn
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨m, ho, hb, hv⟩ := hn.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := ho.src.reads
  have hm := ho.toOpt.fit hn.inst
  have he : phi11 σ = (m.price : Int) + 6 := by
    rcases hl _ hm with hlow | ⟨e, _⟩
    · omega
    have := e.phi hi
    omega
  have := (ha.equality_rank hi hm hl ih h16 he).length
  have := ho.run.surplus hb
  omega

#print axioms lower_short
#print axioms sharp_short

theorem joint_four (hi : Inst37 σ) (hd : σ.Fp.length ≤ 4) : Lower σ ∧ Sharp σ := by
  induction d : σ.Fp.length using Nat.strongRecOn generalizing σ with
  | ind d ih =>
    have il : Below Lower σ := fun τ ht h => (ih τ.Fp.length (by omega) ht (by omega) rfl).1
    have := phi_le (inst11_of_inst37 hi)
    exact ⟨lower_short hi il (by omega), sharp_short hi il (by omega)⟩

theorem lower_five (hi : Inst37 σ) (hd : σ.Fp.length ≤ 5) : Lower σ := by
  have il : Below Lower σ := fun _ h _ => (joint_four h (by omega)).1
  by_cases hp : phi11 σ < 20
  · exact lower_short hi il hp
  have ip : Below Sharp σ := fun _ h _ => (joint_four h (by omega)).2
  have := phi_le (inst11_of_inst37 hi)
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, hi.noAux]; simp
  exact lower_independent hi (by omega) il ip (by omega)

theorem joint_five (hi : Inst37 σ) (hd : σ.Fp.length ≤ 5) : Lower σ ∧ Sharp σ := by
  refine ⟨lower_five hi hd, ?_⟩
  by_cases hp : phi11 σ < 20
  · exact sharp_short hi (fun _ h _ => lower_five h (by omega)) hp
  have := phi_le (inst11_of_inst37 hi)
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, hi.noAux]; simp
  exact five_independent hi (by omega) (by omega)

theorem BadFront.six (h : BadFront σ n a) : 6 ≤ σ.Fp.length := by
  apply Nat.le_of_not_gt
  intro hd
  have := h.price
  have := h.large
  rcases lower_five h.inst (by omega) n h.violation.fit with hl | ⟨he, _⟩
  · omega
  have := he.phi h.inst
  omega

theorem BadFront.potential (h : BadFront σ n a) : 22 ≤ phi11 σ := by
  have := h.six
  have := h.index
  rw [phi11, h.inst.noAux]
  omega

theorem TightFront.six (h : TightFront σ n a) : 6 ≤ σ.Fp.length := by
  apply Nat.le_of_not_gt
  intro hd
  have := h.price
  have := h.large
  have := (joint_five h.inst (by omega)).2 (by omega) h.triangleFree h.unbalanced n
    (h.opt.fit (inst11_of_inst37 h.inst))
  omega

/-- At index four all auxiliary rows unfold, and the original primary
    names are a basis. This restricts a potential counterexample to
    six ranks, even before using the noncritical hypothesis. -/
theorem TightFront.four (h : TightFront σ n a) (hk : σ.Re.length + 4 = 2 * σ.Fp.length) :
    n.X.length = σ.Fp.length ∧ σ.Fp.length ≤ 11 ∧
    ∃ m, Fourth σ m a ∧ m.X = n.X ∧ ∀ q ∈ n.X, m.d q = n.d q := by
  have hp := h.large
  have hv := h.price
  have hl : n.surplus ≤ 3 := by
    have := h.spans.length
    have := h.opt.run.surplus h.basic
    rw [phi11, h.inst.noAux] at hv
    omega
  obtain ⟨m, ho, hb, hx, hy, _, hc, hw, hd⟩ := h.opt.ordinary h.basic
    (h.opt.no_pair (nonconstant h.inst (by omega)) h.basic.normal) hl
  have he : Fourth σ m a := by
    refine ⟨⟨h.inst, by omega, by omega, ho, hb, ?_, h.lowerIH, h.lowerIH.fullRank⟩,
      hp, hk, h.triangleFree, hy⟩
    intro q hq
    rw [hx] at hq
    rw [hw _ hq]
    exact h.reads _ hq
  obtain ⟨hi, _, _, hr⟩ := he.dimensions
  exact ⟨hx ▸ hi, hr, _, he, hx, hd⟩

/-- At potential twenty a smaller-rank lower bound suffices for A. -/
theorem lower_twenty (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 20) : Lower σ := by
  intro t ht
  left
  apply Int.le_of_not_gt
  intro hn
  obtain ⟨n,ho,hb,hc⟩ := ht.best (nonconstant hi (by omega))
  obtain ⟨a,ha⟩ := ho.src.reads
  have hv : Violation σ n a := ⟨hi,ho.toOpt,hb,ha,by omega,by omega,ih⟩
  have := hv.index_five
  rw [phi11, hi.noAux] at hp
  rcases lower_five hi (by omega) _ hv.fit with h | ⟨he,_⟩
  · have := hv.bad
    omega
  have := he.phi hi
  have := hv.large
  omega

#print axioms TightFront.four
#print axioms lower_twenty
#print axioms joint_five
#print axioms joint_four
#print axioms lower_five

structure Remaining : Prop where
  repeated : ∀ σ n a, BadFront σ n a → ∀ q ∈ n.X, n.d q = 2 → Saturated σ n a q → False
  tight : ∀ σ n a, TightFront σ n a → False

theorem Remaining.lower (h : Remaining) (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ip : Below Sharp σ) : Lower σ := by
  rcases lower_or_front hi hp ih ip with hl | ⟨n, a, f⟩
  · exact hl
  obtain ⟨q, hq, hd, hs⟩ := f.repeated
  exact (h.repeated σ n a f q hq hd hs).elim

theorem Remaining.sharp (h : Remaining) (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ip : Below Sharp σ) (hl : Lower σ) : Sharp σ := by
  intro _ ht hu t hfit
  apply Int.le_of_not_gt
  intro hn
  obtain ⟨n, ho, hb, hc, hm, hf⟩ := front_exists hi (by omega) hfit
  obtain ⟨a, ha⟩ := ho.src.reads
  rcases hl n (ho.fit hfit.inst) with he | ⟨he, _⟩
  · exact h.tight σ n a ⟨⟨hi, hp, ht, ih, ip, ho, hb, ha, hm, hf⟩, hl, hu, by omega⟩
  have := he.phi hi
  omega

theorem Remaining.joint (h : Remaining) (hi : Inst37 σ) : Lower σ ∧ Sharp σ := by
  induction d : σ.Fp.length using Nat.strongRecOn generalizing σ with
  | ind d ih =>
    have below (τ : State145) (ht : Inst37 τ) (hd : τ.Fp.length < σ.Fp.length) :=
      ih τ.Fp.length (by omega) ht rfl
    have il : Below Lower σ := fun τ ht hd => (below τ ht hd).1
    have ip : Below Sharp σ := fun τ ht hd => (below τ ht hd).2
    by_cases hs : phi11 σ < 20
    · exact ⟨lower_short hi il hs, sharp_short hi il hs⟩
    have hl := h.lower hi (by omega) il ip
    exact ⟨hl, h.sharp hi (by omega) il ip hl⟩

theorem Remaining.network (h : Remaining) : NetworkStep := by
  intro σ hi hp ht hu n hn _
  exact (h.joint hi).2 hp ht hu n (hn.toOpt.fit (inst11_of_inst37 hi))

/-- The outstanding cases are equivalent to the two network assertions
    together. Only the triangle-free one is used for the final transfer. -/
theorem remaining_iff : Remaining ↔ ∀ σ, Inst37 σ → Lower σ ∧ Sharp σ := by
  refine ⟨fun h _ hi => h.joint hi, fun h => ⟨?_, ?_⟩⟩
  · intro σ n a f _ _ _ _
    have hp := f.large
    have hv := f.price
    rcases (h σ f.inst).1 n f.violation.fit with hl | ⟨he, _⟩
    · omega
    have := he.phi f.inst
    omega
  intro σ n a f
  have hp := f.large
  have hv := f.price
  have := (h σ f.inst).2 (by omega) f.triangleFree f.unbalanced n
    (f.opt.fit (inst11_of_inst37 f.inst))
  omega

#print axioms remaining_iff
#print axioms BadFront.degrees
#print axioms TightFront.degrees
#print axioms Remaining.joint
#print axioms Remaining.network

end KnuthNet
