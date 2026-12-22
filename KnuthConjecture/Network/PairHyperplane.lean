import KnuthConjecture.Network.TripleComparison

set_option autoImplicit false

/-! # Lifting shifts through a codimension-one restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem _root_.X11.Trail.hyperplane {H : Prop} (ht : X11.Trail H σ τ)
    (hd : σ.Fp.length ≤ τ.Fp.length + 1) (hl : BoolLinearForm l)
    (hv : ¬Fixed σ.Dom l) (hf : Fixed τ.Dom l)
    (hz : Shift σ z) (he : l z = false) : Shift τ z := by
  induction ht with
  | refl => exact hz
  | @cut σ t p b hi lin hp ho hc =>
    have same := (Affine.on_half (s := l) lin ⟨_,hl,Same.refl _ _⟩ hi hp ho hf).resolve_left hv
    have hs := X11.netCutSub hi lin hp ho b
    have hb := hs.dom _ (base (cut11 σ t p b))
    have ht := same.diff hb (dom_translate hb hz)
    rw [hl.map_xor,lin.map_xor,he,Bool.xor_false,Bool.xor_self] at ht
    have ht' : t z = false := by simpa [Bool.xor_assoc] using ht.symm
    apply Shift.of_dom (base _)
    exact (cut_dom11 hi lin hp ho b _).mpr ⟨dom_translate hb hz,by
      rw [lin.map_xor,ht',Bool.xor_false]
      exact ((cut_dom11 hi lin hp ho b _).mp (base _)).2⟩
  | trans h k ih ik =>
    rcases h.order with rfl | ha
    · exact ik hd hv hf hz
    rcases k.order with rfl | hb
    · exact ih hd hv hf hz
    omega

theorem on_equal (hl : BoolLinearForm l)
    (h : ∀ z, Shift σ z → z i = z j → l z = z i) :
    (∀ z, Shift σ z → l z = z i) ∨ (∀ z, Shift σ z → l z = z j) := by
  by_cases hv : ∃ z, Shift σ z ∧ l z ≠ z i
  · obtain ⟨z,hz,ne⟩ := hv
    have nd : z i ≠ z j := fun e => ne (h z hz e)
    right
    intro w hw
    by_cases e : w i = w j
    · exact (h w hw e).trans e
    have eq := h _ (hw.add hz) (by simp [xorDir,Bool.eq_not_of_ne nd,Bool.eq_not_of_ne e])
    rw [hl.map_xor] at eq
    unfold xorDir at eq
    rw [Bool.eq_not_of_ne ne, Bool.eq_not_of_ne e, Bool.xor_not, Bool.not_xor] at eq
    exact Bool.xor_left_inj.mp (Bool.not_inj eq)
  exact .inl fun z hz => Classical.byContradiction fun e => hv ⟨_,hz,e⟩

namespace TripleComparison
variable (h : TripleComparison σ τ ρ n a q i j u r)
include h

theorem coherent (he : z (a i) = z (a j)) : Coherent σ ρ z := by
  have ht (w) (hm : w ∈ τ.S) (p) (hp : p ∈ ρ.S)
      (hs : Same ρ.Dom (coord w) (coord p)) : z w = z p := by
    have ne : w ≠ a u := fun eq => varying_coord h.second.sub.inst hp
      (hs.symm.fixed (eq.symm ▸ h.point))
    rw [hs.name h.second.sub.inst (h.remains hm ne) hp]
  intro w hw p hp hs
  by_cases hv : w ∈ τ.S
  · exact ht w hv p hp hs
  by_cases eq : w = a i
  · subst w
    exact he.trans (ht _ (h.first.one_lost h.fit.inst h.prices.1 (by decide)
      h.middle.noAux hw hv (h.reads _ h.right).1 h.ne.symm) _ hp
        ((h.same.symm.restrict h.second.sub.dom).trans hs))
  have eq' : w = a j := Classical.byContradiction fun e => hv (h.outside hw eq e)
  subst w
  exact he.symm.trans (ht _ (h.first.one_lost h.fit.inst h.prices.1 (by decide)
    h.middle.noAux hw hv (h.reads _ h.left).1 h.ne) _ hp
      ((h.same.restrict h.second.sub.dom).trans hs))

theorem lift_shift (hz : Shift σ z) (he : z (a i) = z (a j)) (hu : z (a u) = false) : Shift ρ z := by
  obtain ⟨hp,hq⟩ := h.prices
  have := h.first.rank
  have := h.second.rank
  unfold KnuthNet.drop at *
  apply h.second.trail.hyperplane (l := coord (a u)) (by omega)
    (coordinateEvaluation_boolLinear _) (varying_coord h.first.sub.inst h.kept) h.point _ hu
  exact h.first.trail.hyperplane (l := xor11 (a i) (a j)) (by omega)
    (boolLinear_pair114 _ _) (fun same => h.ne (Same.name same h.fit.inst
      (h.reads _ h.left).1 (h.reads _ h.right).1)) h.same hz (by simp [xor11,he])

end TripleComparison
end KnuthNet
