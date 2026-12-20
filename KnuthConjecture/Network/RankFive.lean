import KnuthConjecture.Network.FullRank
import KnuthConjecture.Network.ShortFace

set_option autoImplicit false

/-! # The blocking face of rank five at potential fourteen -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j p : Nat} {b : Bool}

/-- A neutral cut here has rank four and is already clean. Even if
    its optimum is exceptional, a fixed input would save two units. -/
theorem Neutral.rank_four (e : Neutral σ n i j p b τ) (ih : Below Lower σ)
    (hd : σ.Fp.length = 5) (hp : phi11 σ = 14) (hb : Basic n) (hv : n.price ≤ 8) :
    Inst37 τ ∧ τ.Re.length + 3 ≤ 2 * τ.Fp.length ∧
      ∃ d, Reads τ n d ∧ Spans τ n d := by
  have hl := e.dim
  have hg := e.potential
  have hi := clean_four e.fit.inst (by omega) (by omega)
  have hk : τ.Re.length + 3 ≤ 2 * τ.Fp.length := by
    rw [hp, phi11, hi.noAux] at hg
    omega
  have hs : Sources τ.Dom (Input τ) n := by
    constructor
    intro q hq
    rcases atom_iff.mp (e.fit.atoms q hq) with hf | ⟨t, ht, he⟩
    · obtain ⟨m, _, hr, _, hprice⟩ := e.fit.run.fix_input hb
        (nonconstant hi (by omega)) hq hf
      have hh := ih.bound (e.fit.rebuilt hr) e.accepts (by omega) (by omega)
      have hd' : 0 < n.d q := List.count_pos_iff.mpr (hb.used _ hq)
      omega
    exact ⟨_, ⟨t, ht, rfl⟩, he⟩
  obtain ⟨d, ha⟩ := hs.reads
  have := e.fit.two_inputs hi (by omega)
  exact ⟨hi, hk, d, ha, ha.span e.fit.run hi (by omega) (.inl hk)⟩

/-- At rank five and potential fourteen, equality in A is impossible.
    Any nonuniform period would transfer to an independent read basis
    in rank four. Uniform periods already force rigidity in rank five. -/
theorem rank_five_fourteen (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ)
    (hd : σ.Fp.length = 5) (hp : phi11 σ = 14) (m : Net) (hm : Fit σ m) :
    9 ≤ m.price := by
  apply Nat.le_of_not_gt
  intro low
  have ht := nonconstant hi (by omega)
  obtain ⟨n, ho, hb, hv⟩ := hm.best ht
  have h := ho.toOpt.fit hm.inst
  obtain ⟨a, ha⟩ := ho.src.reads
  have price : n.price = 8 := by
    rcases hl n h with he | ⟨e, _⟩
    · omega
    have := e.rank
    omega
  have hx := ho.run.surplus hb
  have len : n.X.length ≤ 4 := by omega
  have hn : ¬Spans σ n a := fun hs => by have := hs.length; omega
  have hy := h.two_inputs hi (by omega)
  have hm' := hp
  rw [phi11, hi.noAux] at hm'
  have hc : Balanced σ := Classical.byContradiction fun hu =>
    hn (ha.span ho.run hi (by omega) (.inr ⟨by omega, hu⟩))
  have extra (he : 4 ≤ n.X.length) :=
    ho.toOpt.partialPeriod hb ha hi ht he (by omega) hc
  have hu : Uniform σ n a := by
    intro z hz hper i j hi' hj hui huj
    apply Classical.byContradiction
    intro hne
    obtain ⟨_, _, τ, e⟩ := ha.neutral hi h hz hper hi' hj hui huj hne
    obtain ⟨hi'', hk, d, hr, hs⟩ := e.rank_four ih hd hp hb (by omega)
    have := e.dim
    have := hs.length
    obtain ⟨_, hw, _, hu, _, hv, h0, h1⟩ := extra (by omega)
    exact hs.rigid hi'' hr (by omega) hk (hw.restrict ha hr e.restriction) hu hv h0 h1
  have := (hu.basis hi h ha hn).1
  obtain ⟨_, hw, _, hu', _, hv', h0, h1⟩ := extra (by omega)
  exact hu.rigid hi h ha hn (by omega) hc hw hu' hv' h0 h1

#print axioms rank_five_fourteen

/-- An isolated read in a basis at index three cannot have a blocking
    phase. At rank six the resulting price-eight problem needs its
    own argument because full rank at equality starts at sixteen. -/
theorem Blocks.not_isolated (h : Blocks σ n a i j b) (ha : Reads σ n a)
    (hs : Spans σ n a) (hd : n.X.length = σ.Fp.length) (g : Primary σ n i (a i) p)
    (hj : j ∈ n.X) (hne : i ≠ j) (ih : Below Lower σ) (hp : 18 ≤ phi11 σ)
    (hk : σ.Re.length + 3 = 2 * σ.Fp.length) (hv : (n.price : Int) + 6 ≤ phi11 σ) :
    ¬Isolated σ (a i) := by
  intro iso
  let τ := cut11 σ (input11 (a i)) p b
  obtain ⟨_, hz, he⟩ := primary_forms_at g.inst iso g.real g.pivot g.odd b
  change phi11 τ = phi11 σ - 4 at he
  have ht : Inst11 τ := cut_inst11 (inst11_of_inst37 g.inst) _ g.pivot b
  have hi := inst37_of_inst11 ht (ht.accepts (by omega)) hz
  have dim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ g.pivot b
  have hl := ih τ hi (by omega)
  have ih' : Below Lower τ := fun _ h h' => ih _ h (by omega)
  have eq : phi11 σ = 2 * (σ.Fp.length : Int) + 6 := by
    rw [phi11, g.inst.noAux]; omega
  obtain ⟨m, hm, hprice⟩ := h.save ha hs hd g hj hne (by change 10 < phi11 τ; omega)
  change Fit τ m at hm
  by_cases hf : τ.Fp.length = 5
  · have := rank_five_fourteen hi hl ih' hf (by omega) m hm
    omega
  obtain ⟨u, ho, hb, hv'⟩ := hm.best (nonconstant hi (by omega))
  obtain ⟨d, hd'⟩ := ho.src.reads
  have hfit := ho.toOpt.fit ht
  have heq : phi11 τ = (u.price : Int) + 6 := by
    rcases hl _ hfit with hh | ⟨e, _⟩
    · omega
    have := e.rank
    omega
  have := (hd'.equality_rank hi hfit hl ih' (by omega) heq).length
  have := ho.run.surplus hb
  omega

theorem block_three (hi : Inst37 σ) (hl : Lower σ)
    (hp : 16 ≤ phi11 σ) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (h : Fit σ n) (hv : (n.price : Int) + 6 ≤ phi11 σ) :
    ∃ m a, Opt σ.Dom (target σ) (Input σ) m ∧ Basic m ∧ Reads σ m a ∧
      Spans σ m a ∧ m.X.length = σ.Fp.length ∧ m.price = n.price ∧ HasBlock σ m a := by
  have ht := nonconstant hi (by omega)
  obtain ⟨m, ho, hb, he⟩ := h.best ht
  have hm := ho.toOpt.fit h.inst
  obtain ⟨a, ha⟩ := ho.src.reads
  have := hm.two_inputs hi (by omega)
  have hs := ha.span ho.run hi (by omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  have eq : phi11 σ = 2 * (σ.Fp.length : Int) + 6 := by rw [phi11, hi.noAux]; omega
  have hh : phi11 σ = (m.price : Int) + 6 := by
    rcases hl _ hm with low | ⟨e, _⟩
    · omega
    have := e.phi hi
    omega
  have hd : m.X.length = σ.Fp.length := by omega
  refine ⟨m, a, ho.toOpt, hb, ha, hs, hd, by omega, ?_⟩
  apply (ho.toOpt.partial_or_block hb ha ht (by omega) (by omega)).resolve_left
  rintro ⟨w, hw, i, hi', j, hj, hwi, hwj⟩
  exact hs.rigid hi ha hd (by omega) hw hi' hj hwi hwj

theorem strict_three (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ)
    (hp : 18 ≤ phi11 σ) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (ht : ∀ i ∈ σ.Re, Isolated σ i) (m : Net) (hm : Fit σ m) :
    phi11 σ ≤ (m.price : Int) + 5 := by
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨n, a, ho, hb, ha, hs, hd, he, i, hi', j, hj, hne, b, h⟩ :=
    block_three hi hl (by omega) hk hm (by omega)
  obtain ⟨_, g⟩ := ha.primary hi ho hb hi'
  exact h.not_isolated ha hs hd g hj hne ih hp hk (by omega) (ht _ g.real)

#print axioms strict_three

end KnuthNet
