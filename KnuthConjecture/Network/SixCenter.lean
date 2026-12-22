import KnuthConjecture.Network.SixCofactor

set_option autoImplicit false

/-! # The middle layer on six bits of odd parity

Fixing either value of a primary leaves a hard five-sign test.
If two primaries are read only at a common gate, that gate must
separate 00 and 11. Blocking it loses the other read as well. -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

theorem center_rows :
    Rows (checkSix true false) Q (W ∘ Prod.snd) [A ∘ Prod.snd,B ∘ Prod.snd,C ∘ Prod.snd] := by
  intro q h
  have det (a b d e x y z) (u : q a b = q d e) :
      checkSix true false (a,b,x,y,z) = checkSix true false (d,e,x,y,z) := by
    apply h
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact u
    all_goals rfl
  have m : q false false ≠ q true false :=
    fun e => Bool.false_ne_true (det _ _ _ _ true false false e)
  have n : q false false ≠ q true true :=
    fun e => Bool.false_ne_true (det _ _ _ _ false false false e)
  have l : q true false ≠ q true true :=
    fun e => Bool.false_ne_true (det _ _ _ _ false false false e)
  exact l ((Bool.eq_not_of_ne (Ne.symm m)).trans (Bool.eq_not_of_ne (Ne.symm n)).symm)

theorem center_free : Lower (checkSix true false) quint 8 := by
  have h := quint_symm true false
  have r := h.rows center_rows
  have ess : Essential (checkSix true false) quint := by
    intro a L hp
    cases L with
    | nil => have e : 5 = 1 := hp.length_eq; contradiction
    | cons b R => exact (r _ _ _ hp).essential
  have face : Hard Quad (checkSix true false) Q (pull (@Prod.snd Bool Quad) quad) 6 := by
    refine ⟨panel false false,⟨false,fun _ => rfl⟩,?_⟩
    rw [major_side,panel.free]
    exact odd_four true
  exact by_cofactor (ess.changes (by decide)) (by decide) ess.missing
    (h.hard face) (fun _ _ _ hp => (r _ _ _ hp).join)

theorem center_pair : Join (checkSix true false) (extra true) Q
    (pull (@Prod.snd Bool Quad) quad) 6 := by
  intro q h det
  have ne : q false false ≠ q true true := by
    refine distinct_at det (false,true,false,false,false) (true,true,false,false,false)
      ?_ Bool.false_ne_true
    intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rfl
  have go (b) : Lower (checkSix true false)
      (pair (corner b b) (extra true) Q :: pull (@Prod.snd Bool Quad) quad) 6 := by
    apply Lower.discard (panel b b) ⟨false,fun x => by simp [pair,corner,Q,panel]⟩
    rw [major_side,panel.free]
    cases b
    · exact odd_four true
    exact (odd_four true).all_neg
  rcases h.diagonal ne with rfl|rfl <;> exact go _

theorem center_full : Lower (checkSix true false) (six true) 7 := by
  have h := six_symm true false
  refine by_cofactor (d := 5) (β := Quad) center_free.changes (by decide)
    (h.miss (center_free.weaken (by decide))) ?_ (h.join center_pair)
  apply h.hard
  let t : Quad → Quint := fun x => (product true quad x,x)
  have first : extra true ∘ t = fun _ => false := by
    funext x
    simp [extra,quint,t,product,pull,quad,Q]
  refine ⟨t,⟨false,congrFun first⟩,?_⟩
  have eq : checkSix true false ∘ t = five 4 true true := by
    rw [checkSix,sumTest.pull,← as_five]
    change sumTest false ((extra true ∘ t) :: signedFive true) = _
    rw [first]
    funext x
    simp [sumTest,signZ]
  change Lower _ (signedFive true) _
  rw [eq]
  exact odd_five true

#print axioms center_full

end KnuthNet.Restriction
