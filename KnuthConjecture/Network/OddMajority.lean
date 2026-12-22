import KnuthConjecture.Network.NegativeSum

set_option autoImplicit false

/-! # Computing the majority with or without the fourth sign -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def trioPlus := product true trio :: trio

theorem maj_sum (t : Trio) :
    (trioPlus.map (fun h => signZ (h t))).sum = 2 * signZ (apply3 major t) := by
  rw [← show fourSum true (X t) (Y t) (Z t) = 2 * signZ (apply3 major t) from fourSum.major ..]
  simp [trioPlus,trio,product,fourSum,fourth]

theorem maj_perm : Exchangeable (apply3 major) trioPlus := by
  apply Exchangeable.of_perm
  intro T hp
  obtain ⟨a,x,y,z,rfl⟩ : ∃ a x y z, T = [a,x,y,z] := by
    have e : T.length = 4 := hp.length_eq.symm
    match T with
    | [a,x,y,z] => exact ⟨_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at e
  let t (r : Trio) := (x r,y r,z r)
  have read : pull t trioPlus = [a,x,y,z] := by
    change product true trio ∘ t :: pull t trio = _
    rw [product.pull,show pull t trio = [x,y,z] from rfl,product.first hp]
  refine ⟨t,read,?_⟩
  funext r
  have eq := sum_map_perm_int145 (fun h => signZ (h r)) hp
  rw [maj_sum,← read] at eq
  have e : ((pull t trioPlus).map (fun h => signZ (h r))).sum =
      2 * signZ (apply3 major (t r)) := by
    simpa [pull,List.map_map,Function.comp_def] using maj_sum (t r)
  rw [e] at eq
  change apply3 major (t r) = _
  cases a' : apply3 major (t r) <;> cases b : apply3 major r <;>
    simp [a',b,signZ] at eq ⊢

theorem odd_maj : Lower (apply3 major) trioPlus 3 := by
  refine ⟨majority.changes,?_⟩
  intro D s v U G o ch snd ans nd m
  apply Nat.le_of_not_gt
  intro lt
  have miss := maj_perm.miss (majority.weaken (show 3 ≤ 4 by decide))
  obtain ⟨g,H,r,h,le⟩ := m.start majority.changes miss ch snd ans nd lt (by decide)
  have size := h.length
  have l : U.length = 4 := by
    have e := m.perm.length_eq.symm
    rw [List.length_map] at e
    exact e
  rw [List.length_cons] at size
  omega

def outside (c a : Bool) (x : Quad) := neg c (a,x)

theorem control_used (c b : Bool) : ¬Determines (outside c b) (Control.group true) := by
  intro det
  have eq (x : Bool) : outside c b (false,x,x,x) = outside c b (true,x,x,x) := by
    apply det
    intro l m
    simp only [Control.group,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl
  cases c <;> cases b
  · have := eq true;contradiction
  all_goals have := eq false;contradiction

theorem at_control (c b : Bool) (t : Trio) :
    outside c b (b || c,t) = xor (xor c b) (apply3 major t) := by
  change neg c (b,b || c,X t,Y t,Z t) = xor (xor c b) (major (X t) (Y t) (Z t))
  rw [formula]
  cases c
  · cases b <;> simp [test,agree3]
  cases b <;> simp [test,single] <;> cases major (X t) (Y t) (Z t) <;> rfl

theorem control_base (c b : Bool) : Lower (outside c b) quad 5 := by
  apply Lower.fix (a := W) (R := [A,B,C]) _ .rfl (fun t : Trio => (b || c,t)) ⟨_,fun _ => rfl⟩
  · exact Lower.sample id majority .rfl ⟨_,at_control c b⟩
  intro det
  have eq (x : Bool) := det (false,x,x,x) (true,x,x,x) (by
    simp [A,B,C])
  cases c <;> cases b
  · have := eq true;contradiction
  all_goals have := eq false;contradiction

theorem control_extra (c b : Bool) : Lower (outside c b) (Control.fourIn true) 4 := by
  apply Lower.fix (control_used c b) .rfl (fun t : Trio => (b || c,t)) ⟨_,fun _ => rfl⟩
  exact Lower.sample id odd_maj .rfl ⟨_,at_control c b⟩

#print axioms control_base
#print axioms control_extra

end KnuthNet.Restriction.Block
