import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Network.SwitchMixer
import KnuthConjecture.Network.SymbolicCodes

set_option autoImplicit false

/-! # Output formulas in the transmitting phase -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {z : Bits} {r : Row}
    {q i j p : Nat} {t : Sig} {b : Bool} {d : Nat → Nat} {f : Wiring} {g A B C : Box}
    {u w c e l₁ l₂ : Nat} {H : Program} {s : Sig} {y₁ y₂ : Nat} {α : Int} {e₁ e₂ : Nat}
    {δ ε θ ν : Bool} {M : Box} {y₀ : Nat} {α₁ β₁ γ₁ : Bool}

def commonJ (α stop side d : Bool) : Bool → CodeBit :=
  fun E x a _ => through α stop side E x && xor d a

def commonK (α stop side d v z : Bool) : Bool → CodeBit :=
  fun E x a b => xor v b && xor z (xor (through α stop side E x) (xor d a))

private theorem through_linear (α x E : Bool) :
    through α false true E x = xor E (xor α x) := by
  cases E <;> simp [through, controlBit]

theorem switch_truth (α stop side d v z r s h e kind : Bool)
    (side_xor : stop = false → side = true)
    (change : v = true → stop = false)
    (split : z = true → v = false ∧ stop = false)
    (test : Distinguishes kind (inCube (commonJ α stop side d) r s h e)
      (inCube (commonK α stop side d v z) r s h e)) :
    (kind = true → d = v ∧ (v = true → r = false)) ∧
    (kind = false → d = true ∧ z = true ∧ r = false ∧ s = h) := by
  let A (x a b : Bool) := through α stop side (cubic r s h e x a b) x
  change Distinguishes kind (fun x a b => A x a b && xor d a)
    (fun x a b => xor v b && xor z (xor (A x a b) (xor d a))) at test
  -- With both gates blocked x is invisible. Opening the first
  -- one instead forces x to pass through the common signal.
  have off : xor d v ≠ kind := fun eq => test.left eq (by simp) (by simp)
  have visible : A false (!d) v ≠ A true (!d) v := by
    intro eq
    exact test.left (j := !d) (q := v) (by
      rw [Bool.not_xor]
      exact (Bool.eq_not_of_ne (Ne.symm off)).symm) (by simp [eq]) (by simp)
  have no_x (hs : stop = false) : r = false := by
    rw [← Bool.not_eq_true]
    intro hx
    apply visible
    simp [A, hs, side_xor hs, through_linear, cubic, hx]
  constructor
  · intro odd
    exact ⟨Classical.byContradiction fun ne => off ((bne_iff_ne.mpr ne).trans odd.symm),
      fun hv => no_x (change hv)⟩
  intro even
  subst kind
  have dv : d = !v := Bool.eq_not_of_ne (fun eq => off (by simp [eq]))
  subst d
  -- The two extreme sums need separate codes. At the all-v input
  -- the second gate is blocked, at the opposite input the first is.
  have one : A v v v = true := by
    rw [← Bool.not_eq_false]
    intro bad
    have sum := test v v v v (!v) v (by simp [bad]) (by simp)
    cases v <;> simp [fourSum, fourth, signZ] at sum
  have two : xor z (A (!v) (!v) (!v)) = true := by
    rw [← Bool.not_eq_false]
    intro bad
    have sum := test (!v) (!v) (!v) (!v) (!v) v (by simp) (by simp [bad])
    cases v <;> simp [fourSum, fourth, signZ] at sum
  have phase : z = true := by
    rw [← Bool.not_eq_false]
    intro hz
    -- For z=0 a mixed quartet must repeat an extreme code.
    have rev : A (!v) (!v) (!v) = true := by simpa [hz] using two
    cases bit : A (!v) v (!v)
    · have sum := test (!v) v (!v) (!v) (!v) (!v) (by simp [bit]) (by simp [bit, rev, hz])
      cases v <;> simp [fourSum, fourth, signZ] at sum
    have sum := test (!v) v (!v) v v v (by simp [bit, one]) (by simp [bit, hz])
    cases v <;> simp [fourSum, fourth, signZ] at sum
  obtain ⟨hv, hs⟩ := split phase
  have hr := no_x hs
  refine ⟨by simp [hv], phase, hr, ?_⟩
  subst v z
  have rev : A true true true = false := by simpa using two
  have same : A false true true = true := by
    rw [← Bool.not_eq_false]
    intro bad
    have sum := test false true true true true true (by simp) (by simp [bad, rev])
    change (0 : Int) = -4 at sum
    omega
  have eq := one.trans same.symm
  simp [A, hs, side_xor hs, through_linear, cubic] at eq
  apply bxor_false145
  refine Bool.xor_left_inj.mp (show xor (xor s h) α = xor false α from ?_)
  rw [Bool.xor_assoc, Bool.false_xor]
  exact eq.symm

theorem bad_residue (α s : Bool) (k : Int)
    (bad : readsResidue k false (inCube (commonJ α false true true) false s s α)
      (inCube (commonK α false true true false true) false s s α)) : False := by
  have ha := bad false false false false true false
    (by simp only [inCube,commonJ,through_linear,cubic]; bool_ring)
    (by simp only [inCube,commonK,through_linear,cubic]; bool_ring)
  have hb := bad true true true false true false
    (by simp only [inCube,commonJ,through_linear,cubic]; bool_ring)
    (by simp only [inCube,commonK,through_linear,cubic]; bool_ring)
  rw [show fourSum false false false false = 4 from rfl,show fourSum false false true false = 0 from rfl] at ha
  rw [show fourSum false true true true = -4 from rfl,show fourSum false false true false = 0 from rfl] at hb
  omega

/-! ## The two active outputs in terms of the three signs and the affine observation -/

structure SwitchFormula (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) (δ : Bool) (e : Nat) (ε : Bool)
    (M : Box) (y₀ : Nat) (C : Box) (y₁ y₂ : Nat) (α side d v z : Bool) : Prop
    extends SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂ where
  side_xor : M.conj = false → side = true
  straight_w : v = false ↔ e₂ = w
  change_w : v = true → M.conj = false
  split : z = true → v = false ∧ M.conj = false
  upper_code : ∀ x, σ.Dom x → t x = !b →
    (tuned τ n e₁ (phaseBit σ δ (a i)) x && !tuned τ n l₁ (mixBit σ (a i) (a j)) x) =
      codeLine σ (a i) (a j) (a w) δ (gateSignal n e ε) (commonJ α M.conj side d) x
  lower_code : ∀ x, σ.Dom x → t x = !b →
    (tuned τ n e₂ (phaseBit σ δ (a w)) x && tuned τ n l₂ (mixBit σ (a i) (a j)) x) =
      codeLine σ (a i) (a j) (a w) δ (gateSignal n e ε) (commonK α M.conj side d v z) x

namespace SwitchMixer
variable (h : SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂)
include h

theorem formula : ∃ α side d v z,
    SwitchFormula σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂
      α side d v z := by
  obtain ⟨α,side,hside,hs⟩ := h.x_signal
  obtain ⟨d,z,hu,hp⟩ := h.p_signal
  obtain ⟨v,hv,change,hb⟩ := h.last_offset
  refine ⟨α,side,d,v,z,h,hside,hv,change,fun hz => ⟨hv.mpr (h.straight (.inr (hu hz))),
    h.main_xor h.sel.input h.main (.inl (hu hz))⟩,?_,?_⟩
  · intro x hx tx
    have id (a b : Bool) : (a && !xor a b) = (a && b) := by cases a <;> simp
    rw [(hp _ hx tx).1,id,hs _ hx tx]
    rfl
  intro x hx tx
  rw [(hp _ hx tx).2,(hp _ hx tx).1,hs _ hx tx,hb _ hx tx]
  rfl

end SwitchMixer

namespace SwitchFormula
variable (h : SwitchFormula σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂
  α₁ β₁ γ₁ θ ν)
include h

theorem code : CubeCode σ t b u (a i) (a j) (a w) δ (gateSignal n e ε)
    (commonJ α₁ M.conj β₁ γ₁) (commonK α₁ M.conj β₁ γ₁ θ ν) :=
  h.cube h.upper_code h.lower_code

theorem truth {r s z : Bool}
    (wt : CubeWeights σ t u (a i) (a j) (a w) δ (gateSignal n e ε) r s z) :
    (Comparison.reversed σ p u (a i) (a j) (a w) = true →
      γ₁ = θ ∧ (θ = true → r = false)) ∧
    (Comparison.reversed σ p u (a i) (a j) (a w) = false →
      γ₁ = true ∧ ν = true ∧ r = false ∧ s = z) := by
  obtain ⟨_,test⟩ := h.test h.code wt
  exact switch_truth _ _ _ _ _ _ _ _ _ _ _ h.side_xor h.change_w h.split test

theorem positive (pos : Comparison.reversed σ p u (a i) (a j) (a w) = false) :
    e₂ = w ∧ ∃ s : Bool, ∀ x, σ.Dom x → t x = !b →
      gateSignal n e ε x = xor (!α₁) (s && mixBit σ (a j) (a w) x) := by
  obtain ⟨r,s,z,wt⟩ := h.weights
  obtain ⟨ed,ez,rfl,rfl⟩ := (h.truth wt).2 pos
  obtain ⟨ev,em⟩ := h.split ez
  refine ⟨h.straight_w.mp ev,s,fun x hx tx => ?_⟩
  obtain ⟨W,hw⟩ := h.four.group
  have observed := h.code.observes h.face h.linear h.pivot h.odd h.four (h.face.perm.trans hw) wt hx tx
  let R := offset3 σ (a i) (a j) (a w) δ (gateSignal n e ε) false s s
  change readsResidue _ _ (inCube _ _ _ _ (R x)) (inCube _ _ _ _ (R x)) at observed
  rw [pos,ed,ez,ev,h.side_xor em,em] at observed
  have eq : R x = !α₁ := Bool.eq_not_of_ne (by
    intro he
    rw [he] at observed
    exact bad_residue _ _ _ observed)
  have he := offset3.decode σ (a i) (a j) (a w) δ (gateSignal n e ε) false s s x
  change _ = cubic _ _ _ (R x) _ _ _ at he
  rw [he,eq,mixBit.eq σ _ _ δ]
  cases s <;> simp [cubic]

end SwitchFormula

end KnuthNet
