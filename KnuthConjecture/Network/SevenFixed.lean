import KnuthConjecture.Network.SevenFormat
import KnuthConjecture.Network.TwoMarks
import KnuthConjecture.Network.FiveProblem
import KnuthConjecture.Network.TriFace

set_option autoImplicit false

/-! # The cost of fixing one or two of the five inputs -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch

variable {β : Type} {a b f : Quint → Bool} {R : List (Quint → Bool)}

theorem Cheap.one (h : Cheap f) (pm : quint.Perm (a :: R)) (t : β → Quint)
    (fix : ∃ c, ∀ x, a (t x) = c) (low : Restriction.Lower (f ∘ t) (pull t R) 5) : False := by
  obtain ⟨D,s,v,U,G,o,act,⟨m⟩,le⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((pm.symm.trans m.perm).subset List.mem_cons_self)
  have ord := ((pm.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)).cons_inv
  have := low.charge m act.chain act.live act.sound act.result act.nd hi ord fix
  have := List.count_pos_iff.mpr (act.used _ hi)
  omega

theorem labels (m : Nat → Quint → Bool) {U : List Nat} (nd : U.Nodup)
    (pm : (a :: b :: R).Perm (U.map m)) : ∃ i j, i ∈ U ∧ j ∈ U ∧ i ≠ j ∧ m i = a ∧ m j = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (pm.subset List.mem_cons_self)
  have ord := (pm.trans ((List.perm_cons_erase hi).map _)).cons_inv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (ord.subset List.mem_cons_self)
  obtain ⟨ne,hj⟩ := nd.mem_erase_iff.mp hj
  exact ⟨i,j,hi,hj,ne.symm,rfl,rfl⟩

theorem Cheap.two (h : Cheap f) (pm : quint.Perm (a :: b :: R)) (t : β → Quint)
    (fa : ∃ c, ∀ x, a (t x) = c) (fb : ∃ c, ∀ x, b (t x) = c)
    (low : Restriction.Lower (f ∘ t) (pull t R) 4) : False := by
  obtain ⟨D,s,v,U,G,o,act,⟨m⟩,le⟩ := h
  obtain ⟨i,j,hi,hj,ne,rfl,rfl⟩ := labels m.label act.nd (pm.symm.trans m.perm)
  have := (low.two_marks m act.chain act.nd act.sound act.result act.live hi hj ne pm fa fb).1
  have := List.count_pos_iff.mpr (act.used _ hi)
  have := List.count_pos_iff.mpr (act.used _ hj)
  omega

theorem three_cost (k : Int) (bad : k % 3 ≠ 0) (p q : Bool) :
    Restriction.Lower (apply3 (Three.answer k)) [xor p ∘ X,xor q ∘ Y,Z] 4 := by
  have base : Restriction.Lower (apply3 (Three.answer k)) trio 4 := by
    have low := Block.base_price (Three.unbalanced k)
    rw [show Block.fee (Three.unbalanced k) = 4 by simp [Block.fee,Three.unbalanced,bad]] at low
    have order : Restriction.Lower (apply3 (Block.test (Three.unbalanced k))) (pull (Three.orient k) trio) 4 := by
      cases h : Three.turn k
      · simp [pull,Three.orient,trio,h,Function.comp_def]
        exact low
      simpa [X,Y,Z,pull,Three.orient,trio,h,Function.comp_def,negList] using low.all_neg
    refine Restriction.Lower.sample (Three.orient k) order (.refl _) ⟨false,fun t => ?_⟩
    exact (Three.normalized k (X t) (Y t) (Z t)).trans (Bool.false_xor _).symm
  have rot : trio.Perm [Y,X,Z] := .swap _ _ _
  exact ((((base.perm rot).phase q).perm (.swap _ _ _)).phase p)

def withTriple (k : Int) (p : Bool) (w : Quad) :=
  decide ((k + signZ (W w) + fourSum p (A w) (B w) (C w)) % 3 = 0)

/-- Simultaneous negation preserves the phase of a product of three signs. -/
theorem four_cost (k : Int) (p : Bool) : Restriction.Lower (withTriple k p) quad 5 := by
  by_cases rev : k % 3 = 2
  · have pm : (negList quad).Perm (pull opposite quad) := .refl _
    refine Restriction.Lower.sample opposite (triple_lower p true).all_neg pm ⟨false,fun t => ?_⟩
    have neg := fourSum.flip true p (A t) (B t) (C t)
    simp only [Bool.true_xor,show signZ true = -1 from rfl,Int.neg_mul,Int.one_mul] at neg
    change decide ((k + signZ (!W t) + fourSum p (!A t) (!B t) (!C t)) % 3 = 0) = _
    rw [Bool.false_xor,Bool.eq_iff_iff,neg,signZ_not]
    simp [five,test4]
    omega
  have eq : withTriple k p = five 3 p (decide (k % 3 = 1)) := by
    funext w
    rw [Bool.eq_iff_iff]
    simp [withTriple,five,test4]
    split <;> omega
  rw [eq]
  exact triple_lower _ _

#print axioms four_cost

end KnuthNet.Seven
