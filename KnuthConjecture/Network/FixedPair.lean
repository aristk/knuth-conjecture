import KnuthConjecture.Network.FullPair

set_option autoImplicit false

/-! # Combining two dependent data signs leaves the three-input test -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def fused (b : Bool) := pair (corner b b) (last true) F
def keepH (b : Bool) (x : Quad) : Quint := (W x,A x,B x,!b,C x)
def keepJ (b : Bool) (x : Trio) : Quad := (!X x,!Y x,Z x,b)

theorem split_pair (b c) :
    Lower ((neg c ∘ keepH b) ∘ keepJ b)
      (pull (keepJ b) (pull (keepH b) [fused b,Q,V])) (fee c) := by
  have cost := ((base_price c).phase true).perm (.swap _ _ _)
  have cost := ((cost.phase true).perm (.swap _ _ _)).perm
    (List.perm_middle (l₁ := [_,_]) (l₂ := []))
  apply Lower.sample id (cost.phase b)
  · apply List.Perm.of_eq
    simp [pull,Function.comp_def,keepH,keepJ,fused,pair,corner,last,product,data,
      Q,V,F,H,J,W,A,B,C,X,Y,Z]
  refine ⟨false,fun x => ?_⟩
  cases b <;> simp [keepH,keepJ,formula,apply3,major,W,A,B,C,X,Y,Z]

theorem separated (c b) :
    neg c (true,true,b,!b,b) ≠ neg c (true,true,b,!b,!b) ∧
    neg c (true,true,b,b,!b) ≠ neg c (true,true,b,!b,!b) := by
  rw [formula,formula,formula]
  have change (x : Bool) : test c false false x = (x == c) := by
    cases c <;> cases x <;> rfl
  simp only [Bool.not_true,change]
  cases b <;> simp [major]

theorem fused_cost (b c) :
    Lower (neg c) [fused b,Q,V,H,J] (fee c + 2) := by
  apply Lower.fix (a := H) (R := [fused b,Q,V,J]) _
    (List.perm_middle (l₁ := [_,_,_]) (l₂ := [_])) (keepH b) ⟨!b,fun _ => rfl⟩
  · apply Lower.fix (a := J ∘ keepH b) (R := pull (keepH b) [fused b,Q,V]) _
      (List.perm_middle (l₁ := [_,_,_]) (l₂ := [])) (keepJ b)
      ⟨b,fun _ => rfl⟩ (split_pair b c)
    intro det
    apply (separated c b).1
    apply det (true,true,b,b) (true,true,b,!b)
    intro l mem
    simp only [pull,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · simp [fused,pair,corner,F,keepH,A,B,X,Y]
    all_goals rfl
  intro det
  apply (separated c b).2
  apply det
  intro l mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · simp [fused,pair,corner,F,A,X]
  all_goals rfl

theorem diagonal_ne {c q}
    (det : Determines (neg c) [pair q (last true) F,Q,V,H,J]) : q false false ≠ q true true := by
  intro h
  have e := det (true,true,false,false,true) (true,true,true,false,true) (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact h
    all_goals rfl)
  cases c <;> contradiction

theorem negative_data_join (c) : Join (neg c) (last true) F [Q,V,H,J] (fee c + 2) := by
  intro q hq det
  have ne := diagonal_ne det
  rcases hq with rfl|⟨a,b,rfl⟩
  · exact (ne rfl).elim
  have e : a = b := by
    apply Classical.byContradiction
    intro x
    apply ne
    cases a <;> cases b <;> first | rfl | contradiction
  subst a
  exact fused_cost b c

end KnuthNet.Restriction.Block
