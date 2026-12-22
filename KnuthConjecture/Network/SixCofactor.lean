import KnuthConjecture.Network.SixOpposite

set_option autoImplicit false

/-! # Reducing the two other six-sign tests to five signs of odd parity -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

def panel (u p : Bool) (x : Quad) : Quint := (u,if p then opposite x else x)

def rest (p : Bool) := extra p :: pull (@Prod.snd Bool Quad) quad

theorem panel.free (u p) : pull (panel u p) (pull (@Prod.snd Bool Quad) quad) =
    if p then negList quad else quad := by cases p <;> rfl

theorem panel.all (v u p) (eq : xor v u = !p) :
    pull (panel u p) (rest v) = if p then negList (signedFive true) else signedFive true := by
  change (extra v ∘ panel u p) :: pull (panel u p) (pull _ quad) = _
  rw [panel.free]
  have first : extra v ∘ panel u p = fun x => xor p (product true quad x) := by
    funext x
    have h := congrFun (product.pull (panel u p) (pull (@Prod.snd Bool Quad) quad) false) x
    rw [panel.free,Function.comp_apply,product,Bool.false_xor] at h
    rw [Function.comp_apply,extra,product,quint,List.foldr_cons,
      show Q (panel u p x) = u from rfl,← Bool.xor_assoc,eq,h]
    cases p <;> simp [product,negList,quad]
  rw [first]
  cases p <;> simp [signedFive,negList]

theorem panel.sum (v u p c d : Bool) (eq : xor v u = !p)
    (level : (if c then 1 else 0 : Int) + signZ u =
      signZ p * (if d then 1 else 0 : Int)) :
    checkSix v c ∘ panel u p = five 4 true d := by
  have pm : (six v).Perm (Q :: rest v) := List.Perm.swap _ _ _
  rw [checkSix,sumTest.pull,← as_five,pull,sumTest.perm (pm.map _),List.map_cons]
  change sumTest c ((Q ∘ panel u p) :: pull (panel u p) (rest v)) = _
  rw [panel.all _ _ _ eq]
  funext x
  rw [Bool.eq_iff_iff,sumTest,sumTest,decide_eq_true_iff,decide_eq_true_iff,
    List.map_cons,List.sum_cons,← Int.add_assoc,show (Q ∘ panel u p) x = u from rfl,level]
  cases p
  · simp [signZ]
  rw [ite_eq_left rfl,negList.sum]
  cases d <;> simp [signZ] <;> omega

theorem major_side (b) : checkSix true false ∘ panel b b = five 4 true true := by
  apply panel.sum <;> cases b <;> rfl

theorem biased_side (p) : checkSix p true ∘ panel true p = five 4 true false := by
  apply panel.sum <;> cases p <;> rfl

theorem biased_free (p) : Lower (checkSix p true) quint 8 := by
  apply Lower.fix (a := Q) (R := pull (@Prod.snd Bool Quad) quad) _ .rfl (panel true p)
    ⟨true,fun _ => rfl⟩
  · rw [biased_side,panel.free]
    cases p
    · exact Odd.seven
    exact Odd.seven.all_neg
  intro det
  have h := det (false,p,p,p,false) (true,p,p,p,false)
    (by intro a ha;obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha;rfl)
  cases p
  · exact Bool.false_ne_true h
  exact Bool.false_ne_true h

theorem biased_full (p) : Lower (checkSix p true) (six p) 7 := by
  let t := panel true p
  have first : (six p).Perm (Q :: rest p) := List.Perm.swap _ _ _
  have low : Lower (checkSix p true ∘ t) (pull t (rest p)) 6 := by
    unfold t
    rw [biased_side,panel.all p true p (by simp)]
    cases p
    · exact Odd.six
    exact Odd.six.all_neg
  obtain ⟨x,y,h⟩ := low.changes
  have changes : Changes (checkSix p true) := ⟨_,_,h⟩
  refine ⟨changes,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,sound,out,live,_,le⟩ := ch.trim_live snd ans (m.varies changes)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ((first.symm.trans m.perm).mem_iff.mp List.mem_cons_self)
  have pm := (first.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,he] at pm
  by_cases used : i ∈ refs H r
  · have := low.charge m h live sound out nd hi pm.cons_inv ⟨true,by rw [he];intro;rfl⟩
    have := List.count_pos_iff.mpr used
    omega
  have small := h.change (V := U.erase i)
    (fun j hj hu => nd.mem_erase_iff.mpr ⟨fun e => used (e ▸ hj),hu⟩)
    (fun _ hm => h.sep (List.erase_subset hm))
  have miss := (six_symm p true).miss (biased_free p) Q _ first
    (fun x y eq => m.inputs small sound out List.erase_subset x y
      (fun _ hm => eq _ (pm.cons_inv.mem_iff.mpr hm)))
  have := miss.cost small sound out (nd.erase _) { m with perm := pm.cons_inv, read := fun _ hi => m.read _ (List.erase_subset hi) }
  omega

end KnuthNet.Restriction
