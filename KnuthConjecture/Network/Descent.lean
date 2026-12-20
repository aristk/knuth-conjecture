import KnuthConjecture.Network.FirstBox
import KnuthConjecture.Network.Visible
import KnuthConjecture.Network.ZeroGroup

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthSpectrum KnuthEquality

variable {σ τ ρ : State145} {n m : Net} {v u : List Bool} {i j : Nat}

/-- The only possible loss of one unit in A. -/
structure Exceptional (σ : State145) : Prop where
  rank : σ.Fp.length = 4
  length : σ.Re.length = 5
  relation : ∀ p ∈ σ.Fp, parityOver σ.Re (σ.dir p) = false
  unique : ∀ x, σ.Dom x → target σ x = true →
    ∀ y, σ.Dom y → target σ y = true → x = y

def Lower (σ : State145) : Prop :=
  ∀ n : Net, Fit σ n → phi11 σ ≤ (n.price : Int) + 6 ∨
    Exceptional σ ∧ phi11 σ ≤ (n.price : Int) + 7

def Below (P : State145 → Prop) (σ : State145) : Prop :=
  ∀ τ : State145, Inst37 τ → τ.Fp.length < σ.Fp.length → P τ

theorem Exceptional.phi (e : Exceptional σ) (hi : Inst37 σ) : phi11 σ = 14 := by
  rw [phi11, e.rank, e.length, hi.noAux]
  rfl

#print axioms Exceptional.phi

theorem Fit.read_lower (h : Fit σ n) (hi : Inst37 σ) (hp : 4 < phi11 σ) :
    3 ≤ n.price := by
  obtain ⟨m, hm, hb, he⟩ := h.best (nonconstant hi (by omega))
  have := (hm.toOpt.fit h.inst).two_inputs hi hp
  have := hm.run.surplus hb
  omega

#print axioms Fit.read_lower

theorem Fit.index (h : Fit σ n) (hi : Inst37 σ) (hp : 4 < phi11 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length ∨
      σ.Re.length + 2 ≤ 2 * σ.Fp.length ∧ ¬Balanced σ) :
    2 * σ.Fp.length ≤ n.price + 1 := by
  obtain ⟨m, hm, hb, he⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := hm.src.reads
  have hu := (hm.toOpt.fit h.inst).two_inputs hi hp
  have := (ha.span hm.run hi (by omega) hk).length
  have := hm.run.surplus hb
  omega

#print axioms Fit.index

theorem Exceptional.lower (e : Exceptional σ) (hi : Inst37 σ) : Lower σ := by
  intro n hn
  have hp := e.phi hi
  have hg := hn.index hi (by omega) (.inl (by rw [e.rank, e.length]; omega))
  exact .inr ⟨e, by rw [e.rank] at hg; omega⟩

#print axioms Exceptional.lower

theorem lower_small (hi : Inst37 σ) (hp : phi11 σ < 10) : Lower σ := by
  intro n hn
  left
  by_cases hu : 4 < phi11 σ
  · have := hn.read_lower hi hu
    omega
  omega

#print axioms lower_small

theorem sub_rank (h : Sub σ τ) : τ.Fp.length ≤ σ.Fp.length := by
  rcases h.dim with rfl | hl
  · exact Nat.le_refl _
  exact Nat.le_of_lt hl

#print axioms sub_rank

/-- In a violation of A, a restriction saving its price can only
    reach the exceptional list in dimension four. -/
theorem Below.paid (h : Below Lower σ) (ht : Fit τ m) (ha : τ.Accepting) (hp : 10 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hbad : (n.price : Int) + 7 ≤ phi11 σ)
    (hs : (m.price : Int) + bill σ τ ≤ n.price) :
    (n.price : Int) + 7 = phi11 σ ∧ (m.price : Int) + bill σ τ = n.price ∧
    phi11 τ = 14 ∧ m.price = 7 ∧
    ∃ ρ : State145, Sub τ ρ ∧ Inst37 ρ ∧ Fit ρ m ∧ Exceptional ρ := by
  obtain ⟨ρ, hk, hi, he, hm⟩ := ht.clean ha hp
  have hr := h ρ hi (Nat.lt_of_le_of_lt (sub_rank hk) hd) m hm
  unfold bill at *
  rcases hr with hr | ⟨e, hr⟩
  · omega
  have := e.phi hi
  exact ⟨by omega, by omega, by omega, by omega, ρ, hk, hi, hm, e⟩

#print axioms Below.paid

theorem Below.bound (h : Below Lower σ) (ht : Fit τ m) (ha : τ.Accepting) (hp : 10 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) :
    phi11 τ ≤ (m.price : Int) + 6 ∨ phi11 τ = 14 ∧ m.price = 7 := by
  obtain ⟨ρ, hk, hi, he, hm⟩ := ht.clean ha hp
  rcases h ρ hi (Nat.lt_of_le_of_lt (sub_rank hk) hd) m hm with hr | ⟨e, hr⟩
  · exact .inl (by omega)
  have := e.phi hi
  omega

#print axioms Below.bound

theorem Below.large (h : Below Lower σ) (ht : Fit τ m) (hp : 14 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) : phi11 τ ≤ (m.price : Int) + 6 :=
  (h.bound ht (ht.inst.accepts (by omega)) (by omega) hd).resolve_right (by omega)

#print axioms Below.large

theorem Below.same (h : Below Lower σ) (ht : Fit τ m) (hp : 14 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (he : phi11 τ = (m.price : Int) + 6) :
    Opt τ.Dom (target τ) (Input τ) m := by
  apply ht.opt_of_low (varies_large ht.inst (by omega))
  intro t hfit
  have := h.large hfit hp hd
  omega

#print axioms Below.same

theorem Below.tight (h : Below Lower σ) (ht : Fit τ m) (hp : 14 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (he : phi11 τ = (m.price : Int) + 6) :
    ∃ ρ : State145, Sub τ ρ ∧ Inst37 ρ ∧ ρ.Fp.length < σ.Fp.length ∧ phi11 ρ = phi11 τ ∧
      Opt ρ.Dom (target ρ) (Input ρ) m := by
  obtain ⟨ρ, hk, hi, he', hm⟩ := ht.clean (ht.inst.accepts (by omega)) (by omega)
  have hr := Nat.lt_of_le_of_lt (sub_rank hk) hd
  have := h.large hm (by omega) hr
  exact ⟨ρ, hk, hi, hr, by omega, h.same hm (by omega) hr (by omega)⟩

#print axioms Below.tight

/-- At equality every remaining zero group is independent and unread. -/
theorem Below.zero_group (h : Below Lower σ) (ht : Fit τ m) (hp : 14 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (he : phi11 τ = (m.price : Int) + 6)
    (hi : i ∈ τ.S) (hr : i ∉ τ.Re) :
    (∀ j ∈ m.X, ¬ Same τ.Dom (m.port j) (coord i)) ∧
    ∃ z, CosetPts (fun _ => false) (chartDirs τ.Fp τ.dir) z ∧ z i = true ∧
      (∀ j ∈ τ.S, j ≠ i → z j = false) := by
  have hu : ∀ j ∈ m.X, ¬ Same τ.Dom (m.port j) (coord i) := by
    intro j hj hs
    obtain ⟨ρ, hk, ha, hp', _, hf⟩ := zero_section ht.inst
      (ht.inst.accepts (by omega)) (by omega) hi hr
    have hr' := Nat.lt_of_le_of_lt (sub_rank hk) hd
    have hl := h.large (ht.sub hk) (by omega) hr'
    have ho := h.same (ht.sub hk) (by omega) hr' (by omega)
    exact ho.nonconstant (varies_large hk.inst (by omega)) j hj ((hs.restrict hk.dom).fixed hf)
  refine ⟨hu, ?_⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨ρ, hm, hl, _, _, _, _, he'⟩ := ht.refund hi hr hu
    (fun z hz h1 h0 => hn ⟨z, hz, h1, h0⟩)
  have := h.large hm (by omega) (by omega)
  omega

#print axioms Below.zero_group

end KnuthNet
