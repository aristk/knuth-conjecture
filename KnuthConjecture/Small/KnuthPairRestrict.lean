import KnuthConjecture.Small.KnuthConstify

set_option autoImplicit false
namespace KnuthPairRestrict
open KnuthMenu KnuthMenuLemmas KnuthMixedReaders KnuthConstify
open L4GraphReducedMinimal L4ActualGraphCounts

def fix2 (k : Nat) (b1 b2 : Bool) (c : Circuit) : Circuit :=
  fixInput k b2 (fixInput (k + 1) b1 c)

@[simp] theorem fix2_length (k : Nat) (b1 b2 : Bool) (c : Circuit) :
    (fix2 k b1 b2 c).length = c.length := by
  simp [fix2, fixInput_length]

theorem WFFrom_fix2 (k : Nat) (b1 b2 : Bool) (c : Circuit) (hwf : WFFrom 0 c) :
    WFFrom 0 (fix2 k b1 b2 c) :=
  WFFrom_fixInput 0 k b2 _ (WFFrom_fixInput 0 (k + 1) b1 c hwf)

theorem fix2_computes {r k : Nat} {c : Circuit}
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 2) x) (b1 b2 : Bool) :
    ∀ x, circuitOutput (fix2 k b1 b2 c) x = MOD 3 (r + 2 * bn b1 + 2 * bn b2) k x := by
  intro x
  unfold fix2
  rw [circuitOutput_fixInput, circuitOutput_fixInput, hcomp]
  rw [show k + 2 = k + 1 + 1 from rfl, MOD_fixLast, MOD_fixLast]

/-- Fixing two inputs: a circuit for the restricted target, short enough
against `K`, is a menu witness. -/
theorem fix2_witness_of {r k : Nat} {c : Circuit} (hk : 3 ≤ k) (b1 b2 : Bool)
    (d : Circuit) (hdwf : WFFrom 0 d)
    (hd : ∀ x, circuitOutput d x = MOD 3 (r + 2 * bn b1 + 2 * bn b2) k x)
    (hlen : d.length + knuthK (k + 2) r ≤ c.length + knuthK k (r + 2 * bn b1 + 2 * bn b2)) :
    MenuWitness (k + 2) r c :=
  ⟨k, _, d, hk, by omega, hdwf, hd, hlen⟩

theorem fix2_constify_witness {r k : Nat} {c : Circuit} (hk : 3 ≤ k) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 2) x) (b1 b2 : Bool)
    (P : List Nat) (val : Nat → Bool) (hP : Admissible P val (fix2 k b1 b2 c))
    (hPlt : ∀ p ∈ P, p < c.length) (hpos : 0 < c.length)
    (hlast : Keep P val (fix2 k b1 b2 c) (c.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (constify P val (fix2 k b1 b2 c)) q)
    (hthr : knuthK (k + 2) r ≤ P.length + S.length + knuthK k (r + 2 * bn b1 + 2 * bn b2)) :
    MenuWitness (k + 2) r c := by
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := shorten_constify (MOD3_not_const _ k (by omega))
    (MOD3_not_proj _ k (by omega)) (WFFrom_fix2 k b1 b2 c hwf) (fix2_computes hcomp b1 b2)
    P val hP (fun p hp => by simpa using hPlt p hp) (by simpa using hpos)
    (by simpa using hlast) S hnd (fun q hq => ⟨by simpa using (hS q hq).1, (hS q hq).2⟩)
  rw [fix2_length] at hdlen
  exact fix2_witness_of hk b1 b2 d hdwf hdcomp (by omega)

/-- Merge inputs `k + 1, k + 2`, swap input `k` last, fix it to `b`. -/
def mergeFix (k : Nat) (b : Bool) (c : Circuit) : Circuit :=
  fixInput (k + 1) b (relabel (swapIdx k (k + 1)) (mergeLast (k + 2) c))

@[simp] theorem mergeFix_length (k : Nat) (b : Bool) (c : Circuit) :
    (mergeFix k b c).length = c.length := by
  simp [mergeFix, fixInput_length]

theorem WFFrom_mergeFix (k : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom 0 c) :
    WFFrom 0 (mergeFix k b c) :=
  WFFrom_fixInput 0 (k + 1) b _ (WFFrom_relabel _ 0 _ (WFFrom_mergeLast _ c hwf))

theorem mergeFix_computes {r k : Nat} {c : Circuit}
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 3) x) (b : Bool) :
    ∀ x, circuitOutput (mergeFix k b c) x = MOD 3 (r + 1 + 2 * bn b) (k + 1) x := by
  have h1 : ∀ x, circuitOutput (mergeLast (k + 2) c) x = MOD 3 (r + 1) (k + 2) x := by
    intro x
    have := circuitOutput_mergeLast (k + 1) x c
    rw [this, hcomp]
    exact MOD_mergeLast r (k + 1) x
  have h2 := computes_swap (r + 1) (k + 2) k (k + 1) (by omega) (by omega) _ h1
  intro x
  unfold mergeFix
  rw [circuitOutput_fixInput, h2, show k + 2 = k + 1 + 1 from rfl, MOD_fixLast]

theorem mergeFix_get (k : Nat) (b : Bool) (c : Circuit) {q : Nat} (hq : q < c.length) :
    (mergeFix k b c).get ⟨q, by simpa using hq⟩ =
      fixInputGate (k + 1) b (relabelGate (swapIdx k (k + 1))
        (negGate (k + 1) (relabelGate (mergeMap (k + 2)) (c.get ⟨q, hq⟩)))) := by
  simp [mergeFix, fixInput, relabel, mergeLast, negateInput, List.getElem_map]

theorem swapIdx_fix (a b m : Nat) (hma : m ≠ a) (hmb : m ≠ b) : swapIdx a b m = m := by
  simp [swapIdx, hma, hmb]

theorem swapIdx_inj (a b x y : Nat) (h : swapIdx a b x = swapIdx a b y) : x = y := by
  have := congrArg (swapIdx a b) h
  rwa [swapIdx_involutive, swapIdx_involutive] at this

/-- One transposition keeps length-minimality, and witnesses come back. -/
theorem relabel_step {r N : Nat} {c : Circuit} (hmin : LengthMinimalFor (MOD 3 r N) c)
    {a b : Nat} (ha : a < N) (hb : b < N) :
    LengthMinimalFor (MOD 3 r N) (relabel (swapIdx a b) c) ∧
      (MenuWitness N r (relabel (swapIdx a b) c) → MenuWitness N r c) :=
  ⟨lengthMinimalFor_of_same_length hmin (WFFrom_relabel _ 0 c hmin.wf)
      (computes_swap r N a b ha hb c hmin.computes) (relabel_length _ _),
    witness_of_swap⟩

/-- **Three inputs into place**: `a ↦ k + 1`, `b ↦ k + 2`, `v ↦ k`. -/
theorem exists_triple_last {r k : Nat} {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r (k + 3)) c) {a b v : Nat}
    (ha : a < k + 3) (hb : b < k + 3) (hv : v < k + 3)
    (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    ∃ (σ : Nat → Nat) (d : Circuit), LengthMinimalFor (MOD 3 r (k + 3)) d ∧
      d.length = c.length ∧ (MenuWitness (k + 3) r d → MenuWitness (k + 3) r c) ∧
      σ a = k + 1 ∧ σ b = k + 2 ∧ σ v = k ∧
      ∀ p (hp : p < c.length) (hp' : p < d.length),
        d.get ⟨p, hp'⟩ = relabelGate σ (c.get ⟨p, hp⟩) := by
  let σ1 := swapIdx b (k + 2)
  let a1 := σ1 a
  let v1 := σ1 v
  have hσ1b : σ1 b = k + 2 := swapIdx_self b (k + 2)
  have ha1 : a1 ≠ k + 2 := fun he => hab ((swapIdx_eq_right b (k + 2) a).mp he)
  have hv1 : v1 ≠ k + 2 := fun he => hbv.symm ((swapIdx_eq_right b (k + 2) v).mp he)
  have hv1a1 : v1 ≠ a1 := fun he => hav.symm (swapIdx_inj b (k + 2) v a he)
  have ha1lt : a1 < k + 3 := swapIdx_lt_of_lt hb (by omega) ha
  have hv1lt : v1 < k + 3 := swapIdx_lt_of_lt hb (by omega) hv
  let σ2 := swapIdx a1 (k + 1)
  let v2 := σ2 v1
  have hσ2a1 : σ2 a1 = k + 1 := swapIdx_self a1 (k + 1)
  have hσ2k2 : σ2 (k + 2) = k + 2 := swapIdx_fix a1 (k + 1) (k + 2) (Ne.symm ha1) (by omega)
  have hv2k1 : v2 ≠ k + 1 := fun he => hv1a1 ((swapIdx_eq_right a1 (k + 1) v1).mp he)
  have hv2k2 : v2 ≠ k + 2 := by
    intro he
    have h' : σ2 v1 = σ2 (k + 2) := by rw [hσ2k2]; exact he
    exact hv1 (swapIdx_inj a1 (k + 1) v1 (k + 2) h')
  have hv2lt : v2 < k + 3 := swapIdx_lt_of_lt ha1lt (by omega) hv1lt
  let σ3 := swapIdx v2 k
  have hσ3v2 : σ3 v2 = k := swapIdx_self v2 k
  have hσ3k1 : σ3 (k + 1) = k + 1 := swapIdx_fix v2 k (k + 1) (Ne.symm hv2k1) (by omega)
  have hσ3k2 : σ3 (k + 2) = k + 2 := swapIdx_fix v2 k (k + 2) (Ne.symm hv2k2) (by omega)
  obtain ⟨m1, w1⟩ := relabel_step hmin (a := b) (b := k + 2) hb (by omega)
  obtain ⟨m2, w2⟩ := relabel_step m1 (a := a1) (b := k + 1) ha1lt (by omega)
  obtain ⟨m3, w3⟩ := relabel_step m2 (a := v2) (b := k) hv2lt (by omega)
  refine ⟨fun t => σ3 (σ2 (σ1 t)),
    relabel σ3 (relabel σ2 (relabel σ1 c)), m3, by simp,
    fun h => w1 (w2 (w3 h)), ?_, ?_, ?_, ?_⟩
  · show σ3 (σ2 a1) = k + 1
    rw [hσ2a1, hσ3k1]
  · show σ3 (σ2 (σ1 b)) = k + 2
    rw [hσ1b, hσ2k2, hσ3k2]
  · exact hσ3v2
  · intro p hp hp'
    have e3 := relabel_get σ3 (relabel σ2 (relabel σ1 c)) (p := p) (by simpa using hp)
    have e2 := relabel_get σ2 (relabel σ1 c) (p := p) (by simpa using hp)
    have e1 := relabel_get σ1 c hp
    rw [e3, e2, e1, relabelGate_comp, relabelGate_comp]

end KnuthPairRestrict
