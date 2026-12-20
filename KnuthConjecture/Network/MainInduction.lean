import KnuthConjecture.Network.JointInduction
import KnuthConjecture.Network.ProjectedPorts

set_option autoImplicit false

/-! # The triangle-free equality step suffices

The induction on rank uses A, balance, the triangle ports, and the
symmetry conclusion for networks with no primary pair or repeated
primary at an AND. The step for A uses only lower ranks. The triangle
case uses those ranks on the unchanged network or on one transmission.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat}

structure RankClaims (σ : State145) : Prop where
  lower : Lower σ
  balance : BalanceStep σ
  ports : PortStep σ
  symmetry : SymmetryStep σ

namespace Below

variable (ih : Below RankClaims σ)
include ih

theorem lower : Below Lower σ := fun _ h e => (ih _ h e).lower
theorem balance : Below BalanceStep σ := fun _ h e => (ih _ h e).balance
theorem ports : Below PortStep σ := fun _ h e => (ih _ h e).ports
theorem symmetry : Below SymmetryStep σ := fun _ h e => (ih _ h e).symmetry

theorem earlier (hd : τ.Fp.length < σ.Fp.length) : Below RankClaims τ :=
  fun _ h e => ih _ h (Nat.lt_trans e hd)

theorem sharp : Below Sharp σ := fun _ h e =>
  (ih _ h e).balance.sharp h (ih _ h e).lower (ih.earlier e).lower

theorem current_lower (hi : Inst37 σ) : Lower σ :=
  lower_of_hit hi ih.lower ih.sharp fun _ h e => (ih _ h e).ports.hit h (ih.earlier e).lower

end Below

theorem Equality.triangles (h : Equality σ n a) (ht : ¬TriangleFree σ)
    (ih : Below RankClaims σ) : Aligned σ ∧ Ports σ n a := by
  rcases h.triangle_cases ht ih.balance with r | ⟨hp,hk,hm⟩
  · exact r
  apply h.of_direct hp hk ih.balance ih.ports
  rcases h.isolated_or_read hp hk with hi | ⟨_,_,_,_,he⟩
  · exact hi.direct hp hk ht ih.ports ih.symmetry
  apply Classical.byContradiction
  intro hn
  have := he.index_five hn ih.balance ih.ports
  exact hn (he.direct (by rw [phi11,h.inst.noAux]; omega) ih.balance ih.ports ih.symmetry)

#print axioms Below.current_lower
#print axioms Equality.triangles

/-- A potential counterexample to balance or to symmetry in the
    triangle-free part of the induction. -/
structure MainCase (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Equality σ n a where
  below : Below RankClaims σ
  big : 22 ≤ phi11 σ
  index : σ.Re.length + 5 ≤ 2 * σ.Fp.length
  free : TriangleFree σ
  asymmetric : ¬Symmetry σ n a
  ports : Balanced σ → AndPorts n

theorem MainCase.lower (h : MainCase σ n a) : Lower σ := h.below.current_lower h.inst

theorem MainCase.six (h : MainCase σ n a) : 6 ≤ σ.Fp.length := by
  have := phi_le h.fit.inst
  have := h.big
  omega

theorem Equality.symmetry_or_main (h : Equality σ n a) (ih : Below RankClaims σ)
    (hp : 22 ≤ phi11 σ) (ht : TriangleFree σ) (ha : Balanced σ → AndPorts n) :
    Symmetry σ n a ∨ MainCase σ n a := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  have hi := h.index
  have hk : σ.Re.length + 3 ≠ 2 * σ.Fp.length := by
    intro he
    have := strict_three h.inst (ih.current_lower h.inst) h.lowerIH (by omega) he
      (fun _ hm => isolated_of_free ht hm) n h.fit
    have := h.price
    omega
  have ne := mt (h.symmetry_four (by omega) ht) hn
  exact ⟨h,ih,hp,by omega,ht,hn,ha⟩

theorem rank_step (hi : Inst37 σ) (ih : Below RankClaims σ)
    (step : ∀ n a, MainCase σ n a → False) : RankClaims σ := by
  have hl := ih.current_lower hi
  have rule (n a) (h : Equality σ n a) (hp : 22 ≤ phi11 σ) (ht : TriangleFree σ)
      (ha : Balanced σ → AndPorts n) : Symmetry σ n a :=
    (h.symmetry_or_main ih hp ht ha).resolve_right (step _ _)
  have both (n a) (h : Equality σ n a) : Aligned σ ∧ Ports σ n a := by
    by_cases ht : TriangleFree σ
    · by_cases hp : 22 ≤ phi11 σ
      · refine ⟨aligned_of_balanced hi ?_,fun _ hm hn => (hn (isolated_of_free ht hm)).elim⟩
        apply Classical.byContradiction
        intro hn
        exact hn (h.balanced_of_symmetry (by omega) h.index
          (rule n a h hp ht (fun hb => (hn hb).elim)))
      obtain ⟨b,p⟩ := classify_short hi ih.lower (by have := phi_even11 σ; omega)
      exact ⟨b n a h,p n a h⟩
    exact h.triangles ht ih
  exact ⟨hl,fun _ _ h => (both _ _ h).1,fun _ _ h => (both _ _ h).2,
    fun hp ht _ _ h ha => rule _ _ h hp ht (fun _ => ha)⟩

def MainStep : Prop := ∀ σ n a, MainCase σ n a → False

theorem MainStep.claims (step : MainStep) (hi : Inst37 σ) : RankClaims σ := by
  induction d : σ.Fp.length using Nat.strongRecOn generalizing σ with
  | ind d ih =>
    exact rank_step hi (fun τ ht e => ih τ.Fp.length (by omega) ht rfl) (step σ)

theorem MainStep.network (step : MainStep) : NetworkStep := by
  intro σ hi hp ht hu n hn _
  have h := step.claims hi
  exact h.balance.sharp hi h.lower (fun _ h _ => (step.claims h).lower) hp ht hu n
    (hn.toOpt.fit (inst11_of_inst37 hi))

theorem claims_five (hi : Inst37 σ) (hd : σ.Fp.length ≤ 5) : RankClaims σ := by
  obtain ⟨b,p⟩ := classify_five hi hd
  refine ⟨lower_five hi hd,b,p,?_⟩
  intro hp
  have := phi_le (inst11_of_inst37 hi)
  omega

#print axioms rank_step
#print axioms MainStep.network
#print axioms claims_five

end KnuthNet
