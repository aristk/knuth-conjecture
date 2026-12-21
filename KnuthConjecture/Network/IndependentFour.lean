import KnuthConjecture.Network.Splice

set_option autoImplicit false

/-! # The unique projected triangle lifts to an independent negative quartet -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

/-- Any three of these signs may be chosen while fixing all signs
    outside the quartet. The fourth sign is determined by the product. -/
structure IndependentFour (σ : State145) (u i j q : Nat) : Prop where
  group : ∃ W, σ.Re.Perm (u::i::j::q::W)
  left : FlipPair σ i u
  right : FlipPair σ j u
  third : FlipPair σ q u
  negative : NegativeFour σ u i j q

theorem IsolatedCut.independent (hs : IsolatedCut σ τ q b) (hq : q ∈ σ.Re)
    (hb : Balanced σ) (hd : Direct τ u i j) (ha : Aligned τ)
    (lone : ∀ t ∈ τ.Re, t ∉ [u,i,j] → Isolated τ t) : FlipPair σ q u := by
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 hs.inst) hb
  obtain ⟨v,hv,he⟩ := ha.even
  obtain ⟨d,hh,di,dj,rest⟩ := hd.choose (!v i) (!v j)
  let w := xorDir v d
  have hw : Shift τ w := hv.add hh
  have wi : w i = true := by simp [w,xorDir,di]
  have wj : w j = true := by simp [w,xorDir,dj]
  have wu : w u = false := by
    have := hd.rel.pair.dir (coordinateEvaluation_boolLinear _) hw
    simpa [input11,wi,wj] using this.symm
  obtain ⟨hw',wq⟩ := hs.cut.shift.mp hw
  have hu := (hs.real u).mp (hd.rel.real _ List.mem_cons_self)
  refine ⟨_,(show Shift σ z from hz).add hw',by simp [xorDir,hf _ hq,wq],by simp [xorDir,hf _ hu.1,wu],?_⟩
  intro t ht tq tu
  have ht' := (hs.real _).mpr ⟨ht,tq⟩
  have wt : w t = true := by
    by_cases e : t ∈ [u,i,j]
    · simp [tu] at e; rcases e with rfl | rfl <;> assumption
    simp [w,xorDir,he _ ht' (lone _ ht' e),rest _ ht' e]
  simp [xorDir,hf _ ht,wt]

end KnuthChart

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y : Nat}
  {g t A : Box} {f : Wiring} {b : Bool}

theorem AtAnd.four (h : AtAnd σ τ n a q g p b) (ha : Aligned τ)
    (hd : Direct τ u (a i) (a j)) (hl : ∀ l ∈ τ.Re, l ∉ [u,a i,a j] → Isolated τ l) :
    IndependentFour σ u (a i) (a j) (a q) := by
  obtain ⟨W,hw⟩ := h.face.quartet h.prim.real hd
  refine ⟨⟨_,hw.perm.trans ((((List.perm_cons_erase hw.main).cons _).cons _).cons _)⟩,
    h.slice.flip hd.left,h.slice.flip hd.right,
    h.slice.independent h.prim.real h.balanced hd ha hl,?_⟩
  have eq := ha.single h.slice.clean hd hl
  have eq' := h.coefficient
  have neg : triple τ u (a i) (a j) = !(xor (σ.sign (a q)) b) := by
    cases e : triple τ u (a i) (a j) <;> cases l : xor (σ.sign (a q)) b <;>
      simp [signZ,e,l] at eq eq' ⊢ <;> omega
  have signs (l) (hl : l ∈ [u,a i,a j]) : τ.sign l = σ.sign l := by
    have ht := hd.rel.real _ hl
    rw [h.chart] at ht ⊢
    exact primary_sign h.inst h.free h.prim.real h.prim.odd b ht
  intro v hv
  have ph := h.face.sign_phase hd.rel signs hv
  rw [neg] at ph
  apply (@Bool.xor_right_inj (signBit σ v u) _ _).mp
  rw [ph]
  generalize signBit σ v u = l
  unfold signBit xorDir input11
  generalize σ.sign (a q) = s
  generalize v (a q) = d
  cases b <;> cases l <;> cases s <;> cases d <;> decide

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem lone (l) (hl : l ∈ τ.Re) (hn : l ∉ [u,a i,a j]) : Isolated τ l := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,ports,_⟩ := h.mounted h.eq
  obtain ⟨v,r,s,hm,hmem⟩ := ports l hl no
  obtain ⟨t,A,x,y,other⟩ := h.splice hm
  have meet : a r ∈ [u,a i,a j] ∨ a s ∈ [u,a i,a j] := by
    rcases h.overlap other with e | e | e | e <;> simp [← e]
  have hit {r s} (hr : a r ∈ [u,a i,a j]) (hd : Direct τ v (a r) (a s))
      (hm : l ∈ [v,a r,a s]) : False := by
    have := h.triangle.direct.group h.eq.inst hr hd.turn.rel
    apply hn
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact this.1
    · exact hr
    exact this.2.1
  rcases meet with hr | hs
  · exact hit hr hm.direct hmem
  exact hit hs hm.direct.swap (by simpa only [List.mem_cons,List.mem_singleton,or_comm,
    or_left_comm,or_assoc] using hmem)

theorem independent : IndependentFour σ u (a i) (a j) (a q) :=
  h.four (h.mounted h.eq).1 h.triangle.direct h.lone

end Splice
end KnuthNet
