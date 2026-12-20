import KnuthConjecture.Network.InverseCost
import KnuthConjecture.Network.Toll

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P U T Z Q B L W : List Nat} {R S I J : Rows}
variable {σ τ ρ : State145} {v w : Values} {a b : Int} {n i q : Nat}

/-- The extra price of a change to the network. The allowance can be negative. -/
structure Step (σ τ : State145) (v : Values) (X Y : List Nat) (R : Rows) (P T Z : List Nat)
    (S : Rows) (Q : List Nat) (a : Int) : Prop where
  move : Move τ.Dom v X Y R P T Z S Q
  toll : Toll σ τ (cost X Y R P + a - cost T Z S Q)

theorem Step.refl (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ) :
    Step σ σ v X Y R P X Y R P 0 :=
  ⟨Move.refl h hv, (Toll.refl hi).mono (by omega)⟩

#print axioms Step.refl

theorem Step.sub (h : Step σ τ v X Y R P T Z S Q a) : Sub σ τ := h.toll.sub

#print axioms Step.sub

theorem Step.trans (h : Step σ τ v X Y R P T Z S Q a) (k : Step τ ρ v T Z S Q U W J L b) :
    Step σ ρ v X Y R P U W J L (a+b) :=
  ⟨(h.move.restrict k.sub.dom).trans k.move, (h.toll.trans k.toll).mono (by omega)⟩

#print axioms Step.trans

theorem Step.mono (h : Step σ τ v X Y R P T Z S Q a) (hab : a ≤ b) :
    Step σ τ v X Y R P T Z S Q b :=
  ⟨h.move, h.toll.mono (by omega)⟩

#print axioms Step.mono

theorem Step.atoms (h : Step σ τ v X Y R P T Z S Q a) (ha : Atoms σ v X) : Atoms τ v T :=
  ha.move h.sub h.move

#print axioms Step.atoms

def TwoPort (n : Nat) : Prop :=
  ∀ {σ : State145} {v : Values} {X Y P : List Nat} {R : Rows} {q : Nat},
    Inst11 σ → Atoms σ v X → Lin X Y R P → Holds σ.Dom v R → R.length ≤ n → 2 ≤ P.count q →
    ∃ τ T Z S Q, Step σ τ v X Y R P T Z S Q 1 ∧ Fixed τ.Dom (wire v q)

/-- One more request on the original ports. In case the wire is already
    constant the operation costs nothing. -/
theorem Step.request (h : Step σ τ v X Y R P T Z S Q a) (ih : TwoPort n) (ha : Atoms σ v X)
    (hl : Lin X Y R P) (hn : R.length ≤ n) (hp : 2 ≤ P.count q) :
    ∃ ρ U W J L, Step τ ρ v T Z S Q U W J L 1 ∧ Fixed ρ.Dom (wire v q) := by
  by_cases hf : Fixed τ.Dom (wire v q)
  · exact ⟨_, _, _, _, _, (Step.refl h.move.lin h.move.holds h.sub.inst).mono (by omega), hf⟩
  obtain ⟨i, _, he, hc⟩ := h.move.route.keep (List.count_pos_iff.mp (by omega : 0 < P.count q)) hf
  obtain ⟨ρ, U, W, J, L, hs, hi⟩ := ih h.sub.inst (h.atoms ha) h.move.lin h.move.holds
    (Nat.le_trans (h.move.length hl) hn) (Nat.le_trans hp hc)
  exact ⟨_, _, _, _, _, hs, (he.restrict hs.sub.dom).fixed hi⟩

#print axioms Step.request

theorem Step.many (h : Step σ τ v X Y R P T Z S Q a) (ih : TwoPort n) (ha : Atoms σ v X)
    (hl : Lin X Y R P) (hn : R.length ≤ n) (hp : ∀ i ∈ B, 2 ≤ P.count i) :
    ∃ ρ U W J L, Step σ ρ v X Y R P U W J L (a+B.length) ∧ Sub τ ρ ∧ ∀ i ∈ B, Fixed ρ.Dom (wire v i) := by
  induction B generalizing τ T Z S Q a with
  | nil => exact ⟨_, _, _, _, _, h.mono (by simp), sub_refl h.sub.inst, by simp⟩
  | cons i B hi =>
    obtain ⟨μ, A, E, F, C, hs, hf⟩ := h.request ih ha hl hn (hp i List.mem_cons_self)
    obtain ⟨ρ, U, W, J, L, ht, hm, hg⟩ := hi (h.trans hs) (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    refine ⟨_, _, _, _, _, ht.mono (by rw [List.length_cons]; omega), sub_trans hs.sub hm, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf.restrict hm.dom
    exact hg j hj

#print axioms Step.many

end KnuthNet
