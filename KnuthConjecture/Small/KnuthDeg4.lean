import KnuthConjecture.Small.KnuthF1

set_option autoImplicit false
namespace KnuthDeg4
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCritGeneral KnuthCrit5 KnuthF1
open L4GraphReducedMinimal L4ActualGraphCounts

/-- The derivative of `g` in direction `v`. -/
def deriv (v : Nat → Bool) (g : (Nat → Bool) → Bool) (x : Nat → Bool) : Bool :=
  xor (g (shiftIn v x)) (g x)

theorem shiftIn_comm (v w x : Nat → Bool) :
    shiftIn v (shiftIn w x) = shiftIn w (shiftIn v x) := by
  funext i
  simp only [shiftIn]
  cases x i <;> cases v i <;> cases w i <;> rfl

/-- On `H`, every `(d+1)`-fold derivative of `g` along directions in `V` vanishes. -/
def DegOn (V H : (Nat → Bool) → Prop) : Nat → ((Nat → Bool) → Bool) → Prop
  | 0, g => ∀ x v, H x → V v → g (shiftIn v x) = g x
  | d + 1, g => ∀ v, V v → DegOn V H d (deriv v g)

section Degree
variable {V H : (Nat → Bool) → Prop}

theorem DegOn_congr (hVH : ∀ x v, H x → V v → H (shiftIn v x)) :
    ∀ (d : Nat) (g g' : (Nat → Bool) → Bool), (∀ x, H x → g x = g' x) →
      DegOn V H d g → DegOn V H d g'
  | 0, g, g', he, hg => by
      intro x v hx hv
      rw [← he _ (hVH x v hx hv), ← he x hx]
      exact hg x v hx hv
  | d + 1, g, g', he, hg => by
      intro v hv
      apply DegOn_congr hVH d (deriv v g) (deriv v g') _ (hg v hv)
      intro x hx
      show xor (g (shiftIn v x)) (g x) = xor (g' (shiftIn v x)) (g' x)
      rw [he _ (hVH x v hx hv), he x hx]

theorem DegOn_shift (hVH : ∀ x v, H x → V v → H (shiftIn v x)) :
    ∀ (d : Nat) (g : (Nat → Bool) → Bool) (w : Nat → Bool), V w →
      DegOn V H d g → DegOn V H d (fun x => g (shiftIn w x))
  | 0, g, w, hw, hg => by
      intro x v hx hv
      show g (shiftIn w (shiftIn v x)) = g (shiftIn w x)
      rw [shiftIn_comm w v x]
      exact hg _ v (hVH x w hx hw) hv
  | d + 1, g, w, hw, hg => by
      intro v hv
      have heq : deriv v (fun x => g (shiftIn w x)) = fun x => deriv v g (shiftIn w x) := by
        funext x
        show xor (g (shiftIn w (shiftIn v x))) (g (shiftIn w x)) =
          xor (g (shiftIn v (shiftIn w x))) (g (shiftIn w x))
        rw [shiftIn_comm w v x]
      rw [heq]
      exact DegOn_shift hVH d (deriv v g) w hw (hg v hv)

theorem DegOn_xor : ∀ (d : Nat) (g g' : (Nat → Bool) → Bool),
    DegOn V H d g → DegOn V H d g' → DegOn V H d (fun x => xor (g x) (g' x))
  | 0, g, g', hg, hg' => by
      intro x v hx hv
      show xor (g (shiftIn v x)) (g' (shiftIn v x)) = xor (g x) (g' x)
      rw [hg x v hx hv, hg' x v hx hv]
  | d + 1, g, g', hg, hg' => by
      intro v hv
      have heq : deriv v (fun x => xor (g x) (g' x)) =
          fun x => xor (deriv v g x) (deriv v g' x) := by
        funext x
        show xor (xor (g (shiftIn v x)) (g' (shiftIn v x))) (xor (g x) (g' x)) =
          xor (xor (g (shiftIn v x)) (g x)) (xor (g' (shiftIn v x)) (g' x))
        cases g (shiftIn v x) <;> cases g x <;> cases g' (shiftIn v x) <;> cases g' x <;> rfl
      rw [heq]
      exact DegOn_xor d _ _ (hg v hv) (hg' v hv)

theorem DegOn_succ (hVH : ∀ x v, H x → V v → H (shiftIn v x)) :
    ∀ (d : Nat) (g : (Nat → Bool) → Bool), DegOn V H d g → DegOn V H (d + 1) g
  | 0, g, hg => by
      intro v hv x u hx hu
      show xor (g (shiftIn v (shiftIn u x))) (g (shiftIn u x)) = xor (g (shiftIn v x)) (g x)
      rw [hg _ v (hVH x u hx hu) hv, hg x u hx hu, hg x v hx hv]
  | d + 1, g, hg => by
      intro v hv
      exact DegOn_succ hVH d (deriv v g) (hg v hv)

theorem DegOn_le (hVH : ∀ x v, H x → V v → H (shiftIn v x)) {d : Nat} :
    ∀ {d' : Nat}, d ≤ d' → ∀ {g : (Nat → Bool) → Bool}, DegOn V H d g → DegOn V H d' g
  | 0, hdd, g, hg => by
      have : d = 0 := by omega
      subst this
      exact hg
  | k + 1, hdd, g, hg => by
      rcases Nat.lt_or_eq_of_le hdd with hlt | heq
      · exact DegOn_succ hVH k g (DegOn_le hVH (by omega) hg)
      · subst heq
        exact hg

theorem DegOn_const (hVH : ∀ x v, H x → V v → H (shiftIn v x)) (d : Nat) (b : Bool) :
    DegOn V H d (fun _ => b) :=
  DegOn_le hVH (Nat.zero_le d) (fun _ _ _ _ => rfl)

theorem DegOn_of_const (hVH : ∀ x v, H x → V v → H (shiftIn v x)) (d : Nat)
    {g : (Nat → Bool) → Bool} {b : Bool} (hg : ∀ x, H x → g x = b) : DegOn V H d g :=
  DegOn_congr hVH d (fun _ => b) g (fun x hx => (hg x hx).symm) (DegOn_const hVH d b)

theorem DegOn_inp (i : Nat) : DegOn V H 1 (fun x => x i) := by
  intro v _ x u _ _
  show xor (xor (xor (x i) (u i)) (v i)) (xor (x i) (u i)) = xor (xor (x i) (v i)) (x i)
  cases x i <;> cases u i <;> cases v i <;> rfl

theorem DegOn_cand (hVH : ∀ x v, H x → V v → H (shiftIn v x)) (d : Nat) (c : Bool)
    {g : (Nat → Bool) → Bool} (hg : DegOn V H d g) : DegOn V H d (fun x => c && g x) := by
  cases c
  · exact DegOn_of_const hVH d (b := false) (fun _ _ => rfl)
  · exact DegOn_congr hVH d g _ (fun _ _ => rfl) hg

theorem DegOn_and_zero (hVH : ∀ x v, H x → V v → H (shiftIn v x)) :
    ∀ (d : Nat) (g g' : (Nat → Bool) → Bool),
      DegOn V H 0 g → DegOn V H d g' → DegOn V H d (fun x => g x && g' x)
  | 0, g, g', hg, hg' => by
      intro x v hx hv
      show (g (shiftIn v x) && g' (shiftIn v x)) = (g x && g' x)
      rw [hg x v hx hv, hg' x v hx hv]
  | d + 1, g, g', hg, hg' => by
      intro v hv
      apply DegOn_congr hVH d (fun x => g x && deriv v g' x)
      · intro x hx
        show (g x && xor (g' (shiftIn v x)) (g' x)) =
          xor (g (shiftIn v x) && g' (shiftIn v x)) (g x && g' x)
        rw [hg x v hx hv]
        cases g x <;> cases g' (shiftIn v x) <;> cases g' x <;> rfl
      · exact DegOn_and_zero hVH d g (deriv v g') hg (hg' v hv)

/-- **The product rule for degrees.** -/
theorem DegOn_and (hVH : ∀ x v, H x → V v → H (shiftIn v x)) :
    ∀ (n d1 d2 : Nat) (g g' : (Nat → Bool) → Bool), d1 + d2 ≤ n →
      DegOn V H d1 g → DegOn V H d2 g' → DegOn V H (d1 + d2) (fun x => g x && g' x)
  | _, 0, d2, g, g', _, hg, hg' => by
      rw [Nat.zero_add]
      exact DegOn_and_zero hVH d2 g g' hg hg'
  | 0, k + 1, d2, _, _, hn, _, _ => absurd hn (by omega)
  | n + 1, k + 1, d2, g, g', hn, hg, hg' => by
      rw [show k + 1 + d2 = k + d2 + 1 by omega]
      intro v hv
      apply DegOn_congr hVH (k + d2)
        (fun x => xor (deriv v g x && g' (shiftIn v x)) (g x && deriv v g' x))
      · intro x _
        show xor (xor (g (shiftIn v x)) (g x) && g' (shiftIn v x))
            (g x && xor (g' (shiftIn v x)) (g' x)) =
          xor (g (shiftIn v x) && g' (shiftIn v x)) (g x && g' x)
        cases g (shiftIn v x) <;> cases g x <;> cases g' (shiftIn v x) <;> cases g' x <;> rfl
      · apply DegOn_xor
        · exact DegOn_and hVH n k d2 (deriv v g) (fun x => g' (shiftIn v x)) (by omega) (hg v hv)
            (DegOn_shift hVH d2 g' v hv hg')
        · cases d2 with
          | zero =>
              apply DegOn_of_const hVH (k + 0) (b := false)
              intro x hx
              show (g x && xor (g' (shiftIn v x)) (g' x)) = false
              rw [hg' x v hx hv]
              cases g x <;> cases g' x <;> rfl
          | succ j =>
              rw [show k + (j + 1) = k + 1 + j by omega]
              exact DegOn_and hVH n (k + 1) j g (deriv v g') (by omega) hg (hg' v hv)

/-- A function of degree at most 3 has vanishing fourth derivatives. -/
theorem deriv4_eq_false {g : (Nat → Bool) → Bool} (hg : DegOn V H 3 g) {x : Nat → Bool}
    (hx : H x) {v1 v2 v3 v4 : Nat → Bool} (h1 : V v1) (h2 : V v2) (h3 : V v3) (h4 : V v4) :
    deriv v1 (deriv v2 (deriv v3 (deriv v4 g))) x = false := by
  have h0 : DegOn V H 0 (deriv v2 (deriv v3 (deriv v4 g))) := hg v4 h4 v3 h3 v2 h2
  show xor (deriv v2 (deriv v3 (deriv v4 g)) (shiftIn v1 x))
    (deriv v2 (deriv v3 (deriv v4 g)) x) = false
  rw [h0 x v1 hx h1]
  exact Bool.xor_self _

end Degree

theorem val_gate {D : Circuit} (hwf : WFFrom 0 D) {p : Nat} (hp : p < D.length)
    (x : Nat → Bool) :
    (runCircuitAux x [] D).getD p false =
      evalGate (D.getD p GATE_DEFAULT).fn
        (getWire x (runCircuitAux x [] D) (D.getD p GATE_DEFAULT).lhs)
        (getWire x (runCircuitAux x [] D) (D.getD p GATE_DEFAULT).rhs) := by
  rw [runCircuitAux_getD_self x D hwf p hp, ← getD_eq_get_of_lt D p hp GATE_DEFAULT]

theorem refOk {D : Circuit} (hwf : WFFrom 0 D) {p : Nat} (hp : p < D.length) :
    wireRefOk p (D.getD p GATE_DEFAULT).lhs ∧ wireRefOk p (D.getD p GATE_DEFAULT).rhs := by
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hwf p hp
  rw [Nat.zero_add] at hok
  exact hok

/-- **Degree 3 on `H`.** In a circuit whose AND gates are among `aj, b₁, b₂` (`b₁ < b₂`),
with `aj` constant on `H`, every gate has degree at most 3 on `H`. -/
theorem three_and_deg {V H : (Nat → Bool) → Prop} (hVH : ∀ x v, H x → V v → H (shiftIn v x))
    {D : Circuit} (hwf : WFFrom 0 D) {aj b1 b2 : Nat} (h12 : b1 < b2) (hb2 : b2 < D.length)
    (hand : ∀ p, p < D.length → ∀ α β γ : Bool, (D.getD p GATE_DEFAULT).fn = .andLike α β γ →
      p = aj ∨ p = b1 ∨ p = b2)
    {γj : Bool} (hconst : ∀ x, H x → (runCircuitAux x [] D).getD aj false = γj) :
    ∀ p, p < D.length → DegOn V H 3 (fun x => (runCircuitAux x [] D).getD p false) := by
  -- below `b₂`, every gate is `c·B₁ ⊕ λ` on `H` with affine `λ`, and `c = 0` below `b₁`
  have claim1 : ∀ p, p < b2 → ∃ (c : Bool) (l : (Nat → Bool) → Bool),
      (p < b1 → c = false) ∧ DegOn V H 1 l ∧ ∀ x, H x →
        (runCircuitAux x [] D).getD p false =
          xor (c && (runCircuitAux x [] D).getD b1 false) (l x) := by
    intro p
    induction p using Nat.strongRecOn with
    | _ p ih =>
      intro hpb2
      have hp : p < D.length := by omega
      by_cases hpb1 : p = b1
      · refine ⟨true, fun _ => false, fun h' => absurd h' (by omega), DegOn_const hVH 1 false,
          fun x _ => ?_⟩
        rw [hpb1]
        cases (runCircuitAux x [] D).getD b1 false <;> rfl
      · have hwire : ∀ w : Wire, wireRefOk p w → ∃ (c : Bool) (l : (Nat → Bool) → Bool),
            (p < b1 → c = false) ∧ DegOn V H 1 l ∧ ∀ x, H x →
              getWire x (runCircuitAux x [] D) w =
                xor (c && (runCircuitAux x [] D).getD b1 false) (l x) := by
          intro w hw
          cases w with
          | inp i =>
              exact ⟨false, fun x => x i, fun _ => rfl, DegOn_inp i, fun x _ => by simp [getWire]⟩
          | gate k =>
              have hk : k < p := hw
              obtain ⟨c, l, hc, hl, he⟩ := ih k hk (by omega)
              exact ⟨c, l, fun hpb => hc (by omega), hl, fun x hx => he x hx⟩
          | const b =>
              exact ⟨false, fun _ => b, fun _ => rfl, DegOn_const hVH 1 b,
                fun x _ => by simp [getWire]⟩
        obtain ⟨c1, l1, hc1, hl1, he1⟩ := hwire _ (refOk hwf hp).1
        obtain ⟨c2, l2, hc2, hl2, he2⟩ := hwire _ (refOk hwf hp).2
        cases hfn : (D.getD p GATE_DEFAULT).fn with
        | xorLike s =>
            refine ⟨xor c1 c2, fun x => xor (xor (l1 x) (l2 x)) s,
              fun hpb => by rw [hc1 hpb, hc2 hpb]; rfl,
              DegOn_xor 1 _ _ (DegOn_xor 1 _ _ hl1 hl2) (DegOn_const hVH 1 s), fun x hx => ?_⟩
            rw [val_gate hwf hp x, hfn, he1 x hx, he2 x hx]
            simp only [evalGate]
            cases c1 <;> cases c2 <;> cases (runCircuitAux x [] D).getD b1 false <;>
              cases l1 x <;> cases l2 x <;> cases s <;> rfl
        | andLike α β γ =>
            have hpaj : p = aj := by
              rcases hand p hp α β γ hfn with e | e | e
              · exact e
              · exact absurd e hpb1
              · omega
            refine ⟨false, fun _ => γj, fun _ => rfl, DegOn_const hVH 1 γj, fun x hx => ?_⟩
            rw [hpaj, hconst x hx]
            simp
  have hb1 : b1 < D.length := by omega
  -- `B₁` has degree 2
  have hB1 : DegOn V H 2 (fun x => (runCircuitAux x [] D).getD b1 false) := by
    have hwire : ∀ w : Wire, wireRefOk b1 w → ∃ l : (Nat → Bool) → Bool, DegOn V H 1 l ∧
        ∀ x, H x → getWire x (runCircuitAux x [] D) w = l x := by
      intro w hw
      cases w with
      | inp i => exact ⟨fun x => x i, DegOn_inp i, fun x _ => rfl⟩
      | gate k =>
          have hk : k < b1 := hw
          obtain ⟨c, l, hc, hl, he⟩ := claim1 k (by omega)
          refine ⟨l, hl, fun x hx => ?_⟩
          show (runCircuitAux x [] D).getD k false = l x
          rw [he x hx, hc hk]
          simp
      | const b => exact ⟨fun _ => b, DegOn_const hVH 1 b, fun x _ => rfl⟩
    obtain ⟨l1, hl1, he1⟩ := hwire _ (refOk hwf hb1).1
    obtain ⟨l2, hl2, he2⟩ := hwire _ (refOk hwf hb1).2
    cases hfn : (D.getD b1 GATE_DEFAULT).fn with
    | xorLike s =>
        apply DegOn_congr hVH 2 (fun x => xor (xor (l1 x) (l2 x)) s)
        · intro x hx
          show xor (xor (l1 x) (l2 x)) s = (runCircuitAux x [] D).getD b1 false
          rw [val_gate hwf hb1 x, hfn, he1 x hx, he2 x hx]
          rfl
        · exact DegOn_le hVH (by omega)
            (DegOn_xor 1 _ _ (DegOn_xor 1 _ _ hl1 hl2) (DegOn_const hVH 1 s))
    | andLike α β γ =>
        apply DegOn_congr hVH 2 (fun x => xor (xor (l1 x) α && xor (l2 x) β) γ)
        · intro x hx
          show xor (xor (l1 x) α && xor (l2 x) β) γ = (runCircuitAux x [] D).getD b1 false
          rw [val_gate hwf hb1 x, hfn, he1 x hx, he2 x hx]
          rfl
        · exact DegOn_xor 2 _ _
            (DegOn_and hVH 2 1 1 _ _ (Nat.le_refl _) (DegOn_xor 1 _ _ hl1 (DegOn_const hVH 1 α))
              (DegOn_xor 1 _ _ hl2 (DegOn_const hVH 1 β)))
            (DegOn_const hVH 2 γ)
  -- `B₂` has degree 3
  have hB2 : DegOn V H 3 (fun x => (runCircuitAux x [] D).getD b2 false) := by
    have hwire : ∀ w : Wire, wireRefOk b2 w → ∃ (c : Bool) (l : (Nat → Bool) → Bool),
        DegOn V H 1 l ∧ ∀ x, H x → getWire x (runCircuitAux x [] D) w =
          xor (c && (runCircuitAux x [] D).getD b1 false) (l x) := by
      intro w hw
      cases w with
      | inp i => exact ⟨false, fun x => x i, DegOn_inp i, fun x _ => by simp [getWire]⟩
      | gate k =>
          have hk : k < b2 := hw
          obtain ⟨c, l, _, hl, he⟩ := claim1 k hk
          exact ⟨c, l, hl, fun x hx => he x hx⟩
      | const b => exact ⟨false, fun _ => b, DegOn_const hVH 1 b, fun x _ => by simp [getWire]⟩
    obtain ⟨c1, l1, hl1, he1⟩ := hwire _ (refOk hwf hb2).1
    obtain ⟨c2, l2, hl2, he2⟩ := hwire _ (refOk hwf hb2).2
    have hB1' : DegOn V H 3 (fun x => (runCircuitAux x [] D).getD b1 false) :=
      DegOn_le hVH (by omega) hB1
    have hl1' := DegOn_le hVH (show 1 ≤ 3 by omega) hl1
    have hl2' := DegOn_le hVH (show 1 ≤ 3 by omega) hl2
    cases hfn : (D.getD b2 GATE_DEFAULT).fn with
    | xorLike s =>
        apply DegOn_congr hVH 3 (fun x =>
          xor (xor (xor (c1 && (runCircuitAux x [] D).getD b1 false) (l1 x))
            (xor (c2 && (runCircuitAux x [] D).getD b1 false) (l2 x))) s)
        · intro x hx
          show _ = (runCircuitAux x [] D).getD b2 false
          rw [val_gate hwf hb2 x, hfn, he1 x hx, he2 x hx]
          rfl
        · exact DegOn_xor 3 _ _ (DegOn_xor 3 _ _
            (DegOn_xor 3 _ _ (DegOn_cand hVH 3 c1 hB1') hl1')
            (DegOn_xor 3 _ _ (DegOn_cand hVH 3 c2 hB1') hl2')) (DegOn_const hVH 3 s)
    | andLike α β γ =>
        apply DegOn_congr hVH 3 (fun x =>
          xor (xor (xor (xor (c1 && (c2 && (runCircuitAux x [] D).getD b1 false))
            (c1 && ((runCircuitAux x [] D).getD b1 false && xor (l2 x) β)))
            (c2 && (xor (l1 x) α && (runCircuitAux x [] D).getD b1 false)))
            (xor (l1 x) α && xor (l2 x) β)) γ)
        · intro x hx
          show _ = (runCircuitAux x [] D).getD b2 false
          rw [val_gate hwf hb2 x, hfn, he1 x hx, he2 x hx]
          simp only [evalGate]
          cases c1 <;> cases c2 <;> cases (runCircuitAux x [] D).getD b1 false <;>
            cases l1 x <;> cases l2 x <;> cases α <;> cases β <;> cases γ <;> rfl
        · have hla : DegOn V H 1 (fun x => xor (l1 x) α) :=
            DegOn_xor 1 _ _ hl1 (DegOn_const hVH 1 α)
          have hlb : DegOn V H 1 (fun x => xor (l2 x) β) :=
            DegOn_xor 1 _ _ hl2 (DegOn_const hVH 1 β)
          have t1 : DegOn V H 3 (fun x => c1 && (c2 && (runCircuitAux x [] D).getD b1 false)) :=
            DegOn_cand hVH 3 c1 (DegOn_cand hVH 3 c2 hB1')
          have t2 : DegOn V H 3
              (fun x => c1 && ((runCircuitAux x [] D).getD b1 false && xor (l2 x) β)) :=
            DegOn_cand hVH 3 c1 (DegOn_and hVH 3 2 1 _ _ (by omega) hB1 hlb)
          have t3 : DegOn V H 3
              (fun x => c2 && (xor (l1 x) α && (runCircuitAux x [] D).getD b1 false)) :=
            DegOn_cand hVH 3 c2 (DegOn_and hVH 3 1 2 _ _ (by omega) hla hB1)
          have t4 : DegOn V H 3 (fun x => xor (l1 x) α && xor (l2 x) β) :=
            DegOn_le hVH (show 1 + 1 ≤ 3 by omega) (DegOn_and hVH 2 1 1 _ _ (by omega) hla hlb)
          exact DegOn_xor 3 _ _ (DegOn_xor 3 _ _ (DegOn_xor 3 _ _ (DegOn_xor 3 _ _ t1 t2) t3) t4)
            (DegOn_const hVH 3 γ)
  -- every gate has degree 3
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro hp
    have hwire : ∀ w : Wire, wireRefOk p w →
        DegOn V H 3 (fun x => getWire x (runCircuitAux x [] D) w) := by
      intro w hw
      cases w with
      | inp i => exact DegOn_le hVH (show 1 ≤ 3 by omega) (DegOn_inp i)
      | gate k =>
          have hk : k < p := hw
          exact ih k hk (by omega)
      | const b => exact DegOn_const hVH 3 b
    cases hfn : (D.getD p GATE_DEFAULT).fn with
    | xorLike s =>
        apply DegOn_congr hVH 3 (fun x => xor (xor
          (getWire x (runCircuitAux x [] D) (D.getD p GATE_DEFAULT).lhs)
          (getWire x (runCircuitAux x [] D) (D.getD p GATE_DEFAULT).rhs)) s)
        · intro x _
          show _ = (runCircuitAux x [] D).getD p false
          rw [val_gate hwf hp x, hfn]
          rfl
        · exact DegOn_xor 3 _ _ (DegOn_xor 3 _ _ (hwire _ (refOk hwf hp).1)
            (hwire _ (refOk hwf hp).2)) (DegOn_const hVH 3 s)
    | andLike α β γ =>
        rcases hand p hp α β γ hfn with e | e | e
        · rw [e]
          exact DegOn_of_const hVH 3 hconst
        · rw [e]
          exact DegOn_le hVH (by omega) hB1
        · rw [e]
          exact hB2

/-- **The fourth derivative of `MOD₃^{5,1}`.** Along `e_a ⊕ e_b, e_a ⊕ e_c, e_d, e_e` it is 1
at every point supported in `{a}`: both cosets of `x_a ⊕ x_b ⊕ x_c` hold five points of
weight 1 or 4. -/
theorem mod_deriv4 {a b c d e : Nat} (hnd : [a, b, c, d, e].Nodup) (ha : a < 5) (hb : b < 5)
    (hc : c < 5) (hd : d < 5) (he : e < 5) (x0 : Nat → Bool) (hx0b : x0 b = false)
    (hx0c : x0 c = false) (hx0d : x0 d = false) (hx0e : x0 e = false) :
    deriv (fun i => xor (decide (i = a)) (decide (i = b)))
      (deriv (fun i => xor (decide (i = a)) (decide (i = c)))
        (deriv (fun i => decide (i = d)) (deriv (fun i => decide (i = e)) (MOD 3 1 5)))) x0 =
      true := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := ne_of_nodup5 hnd
  have key : ∀ y, MOD 3 1 5 y =
      decide ((bn (y a) + bn (y b) + bn (y c) + bn (y d) + bn (y e)) % 3 = 1 % 3) := by
    intro y
    unfold MOD
    rw [popcount_path hnd ha hb hc hd he y]
  cases hxa : x0 a <;>
    simp [deriv, key, shiftIn, bn, hxa, hx0b, hx0c, hx0d, hx0e, h01, h02, h03, h04, h12, h13,
      h14, h23, h24, h34, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h12,
      Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]

/-- The AND positions of a circuit with three AND gates, one of them at `t`. -/
theorem three_ands {D : Circuit} (hA : Acount D = 3) {t : Nat} (ht : t < D.length)
    {α β γ : Bool} (hft : (D.getD t GATE_DEFAULT).fn = .andLike α β γ) :
    ∃ b1 b2, b1 < b2 ∧ b2 < D.length ∧ ∀ p, p < D.length → ∀ α' β' γ' : Bool,
      (D.getD p GATE_DEFAULT).fn = .andLike α' β' γ' → p = t ∨ p = b1 ∨ p = b2 := by
  have hlen : (KnuthCritical.andPositions D).length = 3 := by
    rw [KnuthCritical.andPositions_length, hA]
  have hsorted : (KnuthCritical.andPositions D).Pairwise (· < ·) :=
    List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range)
  have hlt : ∀ k ∈ KnuthCritical.andPositions D, k < D.length := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp hk).1
  have hmem : ∀ p, p < D.length → ∀ α' β' γ' : Bool,
      (D.getD p GATE_DEFAULT).fn = .andLike α' β' γ' → p ∈ KnuthCritical.andPositions D :=
    fun p hp α' β' γ' hf => KnuthCritical.mem_andPositions hp hf
  obtain ⟨x1, x2, x3, hL⟩ : ∃ x1 x2 x3, KnuthCritical.andPositions D = [x1, x2, x3] := by
    match hm : KnuthCritical.andPositions D, hlen with
    | [x1, x2, x3], _ => exact ⟨x1, x2, x3, rfl⟩
  rw [hL] at hsorted hlt hmem
  have h12 : x1 < x2 := List.rel_of_pairwise_cons hsorted (by simp)
  have h13 : x1 < x3 := List.rel_of_pairwise_cons hsorted (by simp)
  have h23 : x2 < x3 := List.rel_of_pairwise_cons (List.pairwise_cons.mp hsorted).2 (by simp)
  have hx3 : x3 < D.length := hlt x3 (by simp)
  have hcls : ∀ p, p < D.length → ∀ α' β' γ' : Bool,
      (D.getD p GATE_DEFAULT).fn = .andLike α' β' γ' → p = x1 ∨ p = x2 ∨ p = x3 := by
    intro p hp α' β' γ' hf
    have := hmem p hp α' β' γ' hf
    simpa using this
  rcases hcls t ht α β γ hft with e | e | e
  · refine ⟨x2, x3, h23, hx3, fun p hp α' β' γ' hf => ?_⟩
    rcases hcls p hp α' β' γ' hf with e' | e' | e'
    · exact Or.inl (e'.trans e.symm)
    · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr e')
  · refine ⟨x1, x3, h13, hx3, fun p hp α' β' γ' hf => ?_⟩
    rcases hcls p hp α' β' γ' hf with e' | e' | e'
    · exact Or.inr (Or.inl e')
    · exact Or.inl (e'.trans e.symm)
    · exact Or.inr (Or.inr e')
  · refine ⟨x1, x2, h12, by omega, fun p hp α' β' γ' hf => ?_⟩
    rcases hcls p hp α' β' γ' hf with e' | e' | e'
    · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr e')
    · exact Or.inl (e'.trans e.symm)

theorem odd_not_port {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 6) {q p a b c : Nat}
    {sq sp : Bool} (hq : q < D.length) (hp : p < D.length)
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike sp)
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp c) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp c ∧ (D.getD p GATE_DEFAULT).rhs = .gate q)) :
    ¬ KnuthCritical.AndRead D p := by
  rintro ⟨t, ht, α, β, γ, hft, hread⟩
  have hwf := h.minimal.wf
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  have hA : Acount D = 3 := by have := Xcount_Acount_length D; omega
  -- the value of `P`
  have hvq : ∀ x, (runCircuitAux x [] D).getD q false = xor (xor (x a) (x b)) sq := by
    intro x
    rw [val_gate hwf hq x, hfq, hlq, hrq]
    rfl
  have hvp : ∀ x, (runCircuitAux x [] D).getD p false =
      xor (xor (xor (x a) (x b)) (x c)) (xor sq sp) := by
    intro x
    rw [val_gate hwf hp x, hfp]
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      show xor (xor ((runCircuitAux x [] D).getD q false) (x c)) sp = _
      rw [hvq x]
      cases x a <;> cases x b <;> cases x c <;> cases sq <;> cases sp <;> rfl
    · rw [hl, hr]
      show xor (xor (x c) ((runCircuitAux x [] D).getD q false)) sp = _
      rw [hvq x]
      cases x a <;> cases x b <;> cases x c <;> cases sq <;> cases sp <;> rfl
  -- the inputs are distinct and below 5
  have hops := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hq
  have hops' := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hp
  rw [← getD_eq_get_of_lt D q hq GATE_DEFAULT] at hops
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hops'
  have ha : a < 5 := hops.1 a hlq
  have hb : b < 5 := hops.2 b hrq
  have hc : c < 5 := by
    rcases hpq with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact hops'.2 c hr
    · exact hops'.1 c hl
  have hab : a ≠ b := by
    have hnd := no_duplicate_operand_of_lengthMinimal h.minimal h.profile hq
    rw [← getD_eq_get_of_lt D q hq GATE_DEFAULT, hlq, hrq] at hnd
    exact fun e => hnd (by rw [e])
  have hdeg : ∀ (z : Nat) (s : Bool), (∀ x, (runCircuitAux x [] D).getD p false = xor (x z) s) →
      False := by
    intro z s hz
    exact no_DegenAllX_of_lengthMinimal h.minimal h.profile hp
      (Or.inr ⟨.inp z, s, fun k e => (by cases e), fun e => (by cases e), hz⟩)
  have hca : c ≠ a := by
    intro e
    apply hdeg b (xor sq sp)
    intro x
    rw [hvp x, e]
    cases x a <;> cases x b <;> cases sq <;> cases sp <;> rfl
  have hcb : c ≠ b := by
    intro e
    apply hdeg a (xor sq sp)
    intro x
    rw [hvp x, e]
    cases x a <;> cases x b <;> cases sq <;> cases sp <;> rfl
  obtain ⟨d, hd, hdn⟩ := KnuthPath5.exists_outside [a, b, c] (by simp)
  obtain ⟨e, he, hen⟩ := KnuthPath5.exists_outside [a, b, c, d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdn hen
  have hda : d ≠ a := hdn.1
  have hdb : d ≠ b := hdn.2.1
  have hdc : d ≠ c := hdn.2.2
  have hea : e ≠ a := hen.1
  have heb : e ≠ b := hen.2.1
  have hec : e ≠ c := hen.2.2.1
  have hed : e ≠ d := hen.2.2.2
  have hnd : [a, b, c, d, e].Nodup :=
    KnuthPath5.nodup5 hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hea) (Ne.symm hcb) (Ne.symm hdb)
      (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) (Ne.symm hed)
  -- the blocking value, the coset and the directions
  obtain ⟨bb, hblock⟩ : ∃ bb, ∀ x, (runCircuitAux x [] D).getD p false = bb →
      (runCircuitAux x [] D).getD t false = γ := by
    rcases hread with hl | hr
    · refine ⟨α, fun x hx => ?_⟩
      rw [val_gate hwf ht x, hft, hl]
      show xor (xor ((runCircuitAux x [] D).getD p false) α && _) γ = γ
      rw [hx]
      simp
    · refine ⟨β, fun x hx => ?_⟩
      rw [val_gate hwf ht x, hft, hr]
      show xor (_ && xor ((runCircuitAux x [] D).getD p false) β) γ = γ
      rw [hx]
      simp
  let V : (Nat → Bool) → Prop := fun v => xor (xor (v a) (v b)) (v c) = false
  let H : (Nat → Bool) → Prop := fun x => (runCircuitAux x [] D).getD p false = bb
  have hVH : ∀ x v, H x → V v → H (shiftIn v x) := by
    intro x v hx hv
    show (runCircuitAux (shiftIn v x) [] D).getD p false = bb
    rw [hvp, ← hx, hvp]
    have hv' : xor (xor (v a) (v b)) (v c) = false := hv
    simp only [shiftIn]
    revert hv'
    cases x a <;> cases x b <;> cases x c <;> cases v a <;> cases v b <;> cases v c <;>
      simp
  obtain ⟨b1, b2, h12, hb2, hand⟩ := three_ands hA ht hft
  have hdeg3 := three_and_deg hVH hwf h12 hb2 hand hblock (D.length - 1) (by omega)
  have hout : (fun x => (runCircuitAux x [] D).getD (D.length - 1) false) = MOD 3 1 5 := by
    funext x
    rw [← output_eq_getD_last D x h.pos]
    exact computes5 h x
  rw [hout] at hdeg3
  -- a base point in `H`
  obtain ⟨x0, hx0, hx0b, hx0c, hx0d, hx0e⟩ : ∃ x0 : Nat → Bool, H x0 ∧ x0 b = false ∧
      x0 c = false ∧ x0 d = false ∧ x0 e = false := by
    by_cases hs : xor sq sp = bb
    · refine ⟨fun _ => false, ?_, rfl, rfl, rfl, rfl⟩
      show (runCircuitAux (fun _ => false) [] D).getD p false = bb
      rw [hvp]
      simpa using hs
    · refine ⟨fun i => decide (i = a), ?_, decide_eq_false (Ne.symm hab), decide_eq_false hca,
        decide_eq_false hda, decide_eq_false hea⟩
      show (runCircuitAux (fun i => decide (i = a)) [] D).getD p false = bb
      rw [hvp]
      simp only [decide_true, Ne.symm hab, hca, decide_false]
      cases hbb : bb <;> cases hsq : xor sq sp <;> simp_all
  have hzero := deriv4_eq_false hdeg3 hx0
    (v1 := fun i => xor (decide (i = a)) (decide (i = b)))
    (v2 := fun i => xor (decide (i = a)) (decide (i = c)))
    (v3 := fun i => decide (i = d)) (v4 := fun i => decide (i = e))
    (by show xor (xor _ _) _ = false; simp [hab, Ne.symm hab, hca, hcb])
    (by show xor (xor _ _) _ = false; simp [Ne.symm hab, hca, Ne.symm hca, Ne.symm hcb])
    (by
      show xor (xor (decide (a = d)) (decide (b = d))) (decide (c = d)) = false
      rw [decide_eq_false (Ne.symm hda), decide_eq_false (Ne.symm hdb),
        decide_eq_false (Ne.symm hdc)]
      rfl)
    (by
      show xor (xor (decide (a = e)) (decide (b = e))) (decide (c = e)) = false
      rw [decide_eq_false (Ne.symm hea), decide_eq_false (Ne.symm heb),
        decide_eq_false (Ne.symm hec)]
      rfl)
  rw [mod_deriv4 hnd ha hb hc hd he x0 hx0b hx0c hx0d hx0e] at hzero
  cases hzero

/-- Multiplication of a linear form by a Boolean coefficient. -/
def scaleMask (b : Bool) (M : Nat → Bool) : Nat → Bool := fun i => b && M i

theorem dot_scaleMask (b : Bool) (M v : Nat → Bool) :
    ∀ n, dot n (scaleMask b M) v = (b && dot n M v) := by
  intro n
  cases b with
  | false =>
      have hz : scaleMask false M = fun _ => false := by
        funext i
        simp [scaleMask]
      rw [hz]
      exact dot_zero_coeff _ v n (by intro i hi; rfl)
  | true =>
      have hz : scaleMask true M = M := by
        funext i
        simp [scaleMask]
      rw [hz]
      rfl

/-- A four-term linear combination of masks over `F₂`. -/
def xorFourMasks (c0 c1 c2 c3 : Bool) (M0 M1 M2 M3 : Nat → Bool) : Nat → Bool :=
  fun i => xor (xor (xor (scaleMask c0 M0 i) (scaleMask c1 M1 i))
    (scaleMask c2 M2 i)) (scaleMask c3 M3 i)

theorem dot_xorFourMasks (c0 c1 c2 c3 : Bool) (M0 M1 M2 M3 v : Nat → Bool) (n : Nat) :
    dot n (xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3) v =
      xor (xor (xor (c0 && dot n M0 v) (c1 && dot n M1 v))
        (c2 && dot n M2 v)) (c3 && dot n M3 v) := by
  unfold xorFourMasks
  rw [dot_xor, dot_xor, dot_xor]
  rw [dot_scaleMask, dot_scaleMask, dot_scaleMask, dot_scaleMask]

private theorem dot_form_congr (L M v : Nat → Bool) :
    ∀ n, (∀ i, i < n → L i = M i) → dot n L v = dot n M v
  | 0, _ => rfl
  | n + 1, h => by
      simp only [dot]
      rw [dot_form_congr L M v n (fun i hi => h i (by omega)), h n (by omega)]

/-- Three masks cannot control every AND-read XOR mask if a fourth mask is
their linear combination. -/
private theorem rank_pivot_mask {D : Circuit} (h : CritAt 4 1 D)
    (M0 M1 M2 M3 : Nat → Bool)
    (hcover : ∀ k, k < D.length →
      (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
      KnuthCritical.AndRead D k →
      (runMask [] D).getD k (fun _ => false) = M0 ∨
      (runMask [] D).getD k (fun _ => false) = M1 ∨
      (runMask [] D).getD k (fun _ => false) = M2 ∨
      (runMask [] D).getD k (fun _ => false) = M3)
    (hspan : ∀ v, (∀ L ∈ [M1, M2, M3], dot 5 L v = false) → dot 5 M0 v = false) : False := by
  apply KnuthCrit5.rank h [M1, M2, M3] (by simp)
  intro v _ horth k hk hfk hread
  rcases hcover k hk hfk hread with h0 | h1 | h2 | h3
  · rw [h0]
    exact hspan v (fun L hL => horth L hL)
  · rw [h1]
    exact horth M1 (by simp)
  · rw [h2]
    exact horth M2 (by simp)
  · rw [h3]
    exact horth M3 (by simp)

/-- If every AND-read XOR mask is among four named masks, the masks are
linearly independent: any nonzero `F₂` relation would let `rank` control all
AND ports with the other three. -/
theorem four_port_masks_independent {D : Circuit} (h : CritAt 4 1 D)
    (M0 M1 M2 M3 : Nat → Bool)
    (hcover : ∀ k, k < D.length →
      (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
      KnuthCritical.AndRead D k →
      (runMask [] D).getD k (fun _ => false) = M0 ∨
      (runMask [] D).getD k (fun _ => false) = M1 ∨
      (runMask [] D).getD k (fun _ => false) = M2 ∨
      (runMask [] D).getD k (fun _ => false) = M3)
    (c0 c1 c2 c3 : Bool)
    (hrel : ∀ i, i < 5 → xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3 i = false) :
    c0 = false ∧ c1 = false ∧ c2 = false ∧ c3 = false := by
  have hdotZero (v : Nat → Bool) : dot 5 (xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3) v = false := by
    have heq := dot_form_congr (xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3)
      (fun _ => false) v 5 (fun i hi => hrel i hi)
    rw [heq]
    exact dot_zero_coeff _ v 5 (by intro i hi; rfl)
  have hdot (v : Nat → Bool) :
      xor (xor (xor (c0 && dot 5 M0 v) (c1 && dot 5 M1 v))
        (c2 && dot 5 M2 v)) (c3 && dot 5 M3 v) = false := by
    have hz := hdotZero v
    rw [dot_xorFourMasks] at hz
    exact hz
  have hc0 : c0 = false := by
    cases c0 with
    | false => rfl
    | true =>
        exfalso
        apply rank_pivot_mask h M0 M1 M2 M3 hcover
        intro v horth
        have h1 : dot 5 M1 v = false := horth M1 (by simp)
        have h2 : dot 5 M2 v = false := horth M2 (by simp)
        have h3 : dot 5 M3 v = false := horth M3 (by simp)
        simpa [h1, h2, h3] using hdot v
  have hc1 : c1 = false := by
    cases c1 with
    | false => rfl
    | true =>
        exfalso
        apply rank_pivot_mask h M1 M0 M2 M3 (by
          intro k hk hfk hread
          rcases hcover k hk hfk hread with h0 | h1 | h2 | h3
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
        intro v horth
        have h0 : dot 5 M0 v = false := horth M0 (by simp)
        have h2 : dot 5 M2 v = false := horth M2 (by simp)
        have h3 : dot 5 M3 v = false := horth M3 (by simp)
        simpa [h0, h2, h3] using hdot v
  have hc2 : c2 = false := by
    cases c2 with
    | false => rfl
    | true =>
        exfalso
        apply rank_pivot_mask h M2 M0 M1 M3 (by
          intro k hk hfk hread
          rcases hcover k hk hfk hread with h0 | h1 | h2 | h3
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inr h3)))
        intro v horth
        have h0 : dot 5 M0 v = false := horth M0 (by simp)
        have h1 : dot 5 M1 v = false := horth M1 (by simp)
        have h3 : dot 5 M3 v = false := horth M3 (by simp)
        simpa [h0, h1, h3] using hdot v
  have hc3 : c3 = false := by
    cases c3 with
    | false => rfl
    | true =>
        exfalso
        apply rank_pivot_mask h M3 M0 M1 M2 (by
          intro k hk hfk hread
          rcases hcover k hk hfk hread with h0 | h1 | h2 | h3
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inl h3)
        intro v horth
        have h0 : dot 5 M0 v = false := horth M0 (by simp)
        have h1 : dot 5 M1 v = false := horth M1 (by simp)
        have h2 : dot 5 M2 v = false := horth M2 (by simp)
        simpa [h0, h1, h2] using hdot v
  exact ⟨hc0, hc1, hc2, hc3⟩

end KnuthDeg4
