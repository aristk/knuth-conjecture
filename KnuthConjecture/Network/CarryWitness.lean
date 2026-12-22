import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.CarrySlope

set_option autoImplicit false

/-! # A same-answer witness for every replacement output -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

namespace CarryCode
variable (h : CarryCode σ τ n a q t p b g H m f u i j A B e c T' P' s δ θ L' R')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

variable {X' Y' D' : Bool}


theorem evaluated (hx : σ.Dom x) (tx : xor (t x) b = true) :
    n.v x A.dst = xor θ (gateCode L' R' (s x) (α x) (β x)) := by
  rw [h.eval x hx tx (n.v x) (fun _ _ => rfl) (fun _ hc => h.follows _ (h.subG hc) _ hx),
    h.formula _ hx,tx,Bool.true_and]
  simp

theorem states (layout : Layout σ t u (a i) (a j) π s X' Y')
    (hx : σ.Dom x) (tx : xor (t x) b = true) :
    ∃ d, n.v x A.dst = xor θ (reading L' R' X' Y' d (α x) (β x)) ∧
      ∀ a' b', ∃ y, F x y ∧ Selected σ π true (a i) (a j) y = selectPair true a' b' ∧
        n.v y A.dst = xor θ (reading L' R' X' Y' d a' b') := by
  obtain ⟨d,hd,choose⟩ := layout x hx
  refine ⟨d,by rw [h.evaluated hx tx,hd];rfl,?_⟩
  intro a' b'
  obtain ⟨y,hy,hi,hj,hs⟩ := choose a' b'
  exact ⟨_,hy,by rw [Selected,hi,hj],by
    rw [h.evaluated hy.right (by rw [← hy.side];exact tx),hs,hi,hj];rfl⟩

theorem rules (layout : Layout σ t u (a i) (a j) π s X' Y') :
    ∃ d, Replaces L' R' X' Y' d := by
  obtain ⟨x,hx,tx,test⟩ := h.face.sensitive_three h.mounted.direct.rel h.many_signs true
  obtain ⟨d,_,choose⟩ := h.states layout hx tx
  refine gateCode.replacement _ _ _ _ ⟨d,?_⟩
  intro a' b' c' d' eq
  obtain ⟨y,hy,sy,py⟩ := choose a' b'
  obtain ⟨z,hz,sz,pz⟩ := choose c' d'
  rw [← sy,← sz]
  exact test _ _ hy hz (h.test h.other h.route (hy.symm.trans hz) (by rw [py,pz,eq]))

theorem witness (layout : Layout σ t u (a i) (a j) π s X' Y')
    (good : Replaces L' R' X' Y' D') (hx : σ.Dom x) (tx : xor (t x) b = true) :
    ∃ y, F x y ∧ target σ x = target σ y ∧
      n.v y A.dst = xor θ (gateCode L' R' (replacement D' (β x)) (α x) (β x)) := by
  obtain ⟨d,old,choose⟩ := h.states layout hx tx
  obtain ⟨stay,hit⟩ := good.2 d (α x) (β x)
  by_cases test : TestsPair (reading L' R' X' Y' d)
  · exact ⟨x,⟨hx,hx,rfl,fun _ _ _ => rfl⟩,rfl,by rw [old,stay test]⟩
  obtain ⟨a',b',eq⟩ := hit
  obtain ⟨y,hy,_,py⟩ := choose a' b'
  refine ⟨_,hy,?_,by rw [py,eq]⟩
  apply Classical.byContradiction
  intro diff
  apply test
  intro i' j' k' l' he
  obtain ⟨v,hv,sv,pv⟩ := choose i' j'
  obtain ⟨w,hw,sw,pw⟩ := choose k' l'
  have ee := h.test h.other h.route (hv.symm.trans hw) (by rw [pv,pw,he])
  let sel := Selected σ π true (a i) (a j)
  have both {v w} (hv : F x v) (hw : F x w) (hs : sel v = sel w) :
      target σ v = target σ w :=
    h.face.answer_three h.mounted.direct.rel (hv.symm.trans hw) (by rw [← hv.side];exact tx) hs
  have hn : sel x ≠ sel y := fun e => diff (h.face.answer_three h.mounted.direct.rel hy tx e)
  rw [← sv,← sw]
  change sel v = sel w
  apply Classical.byContradiction
  intro off
  have alt (x y v w : Bool) (xy : x ≠ y) (vw : v ≠ w) :
      (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
    by_cases h : x = v
    · subst v
      exact .inl ⟨rfl,same_other vw.symm xy.symm⟩
    exact .inr ⟨same_other vw.symm h,same_other (Ne.symm h) xy.symm⟩
  have hf : F x x := ⟨hx,hx,rfl,fun _ _ _ => rfl⟩
  rcases alt _ _ _ _ hn off with ⟨ev,ew⟩ | ⟨ew,ev⟩
  · exact diff ((both hf hv ev).trans (ee.trans (both hy hw ew).symm))
  exact diff ((both hf hw ew).trans (ee.symm.trans (both hy hv ev).symm))

end CarryCode
end KnuthNet
