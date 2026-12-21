import KnuthConjecture.Network.NoSix

set_option autoImplicit false

/-! # Sign sums along a sequence of cuts -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

def score (σ : State145) (v : Bits) : Int :=
  bias σ + (σ.Re.map (term σ v)).sum

theorem score_eq (hi : Inst11 σ) :
    score σ v % 3 = ((wsumOver σ.sign σ.Re v : Int) - σ.r) % 3 := by
  rw [score,bias,c0 hi]
  have := term_sum σ v σ.Re
  omega

theorem score_cut (hi : Inst11 σ) {l : Signal11} (hp : p ∈ σ.Fp)
    (hv : (cut11 σ l p b).Dom v) :
    score (cut11 σ l p b) v % 3 = score σ v % 3 := by
  rw [score_eq (cut_inst11 hi l hp b),score_eq hi]
  let P := sect145 σ l p b
  have hc : P.Pre := sect145_pre hi.pre l hp b
  have hs := wsum_clean145 hc (y := v) hv
  have hn := wsum_cleanRe145 P v
  change ((↑(wsumOver (clean145 P).sign (clean145 P).Re v) : Int) -
    ↑(P.r + 2 * mconst145 P)) % 3 = ((wsumOver P.sign P.Re v : Int) - P.r) % 3
  omega

end KnuthChart

namespace X11.Trail
open KnuthMatrix KnuthNet KnuthChart

variable {σ τ ρ : State145} {P : Prop} {v : Bits}

theorem sub (h : Trail P σ τ) (hi : Inst11 σ) : Sub σ τ := by
  induction h with
  | refl => exact sub_refl hi
  | cut hi hl hp ho => exact netCutSub hi hl hp ho _
  | trans _ _ ih ik =>
    have ht := ih hi
    exact sub_trans ht (ik ht.inst)

theorem subset (h : Trail P σ τ) : τ.S ⊆ σ.S := by
  induction h with
  | refl => exact fun _ e => e
  | @cut σ l p b hi hl hp ho hc =>
    intro i he
    let A := sect145 σ l p b
    exact ((mem_nz145 A i).mp ((mem_reps145 A i).mp he).1).1
  | trans _ _ ih ik => exact fun _ e => ih (ik e)

theorem score (h : Trail P σ τ) (hi : Inst11 σ) (hv : τ.Dom v) :
    KnuthChart.score τ v % 3 = KnuthChart.score σ v % 3 := by
  induction h with
  | refl => rfl
  | cut h hl hp => exact score_cut h hp hv
  | trans h k ih ik =>
    have ht := (h.sub hi).inst
    exact (ik ht hv).trans (ih hi ((k.sub ht).dom _ hv))

theorem clean (h : Trail True σ τ) (hi : Inst11 σ) (he : aux145 τ = 0) :
    aux145 σ = 0 ∧ σ.S.length ≤ τ.S.length + (σ.Fp.length - τ.Fp.length) := by
  induction h with
  | refl => exact ⟨he,by omega⟩
  | @cut σ l p b hi hl hp ho hc =>
    have hs := subset (.one hi hl hp ho b)
    have ht := cut_inst11 hi l hp b
    have := nodup_length_le145 _ _ ht.pre.Snodup (fun i e => hs e)
    have := nodup_length_le145 _ _ ht.pre.Renodup ht.pre.realSub
    have := nodup_length_le145 _ _ hi.pre.Renodup hi.pre.realSub
    have := cut_dim11 l hp b
    have hh := hc trivial
    unfold cost11 phi11 aux145 at *
    omega
  | trans h k ih ik =>
    obtain ⟨a,e⟩ := ik (h.sub hi).inst he
    obtain ⟨c,d⟩ := ih hi a
    refine ⟨c,?_⟩
    rcases h.order with rfl | _ <;> rcases k.order with rfl | _ <;> omega

end X11.Trail
