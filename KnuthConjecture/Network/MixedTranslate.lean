import KnuthConjecture.Network.MixedFour

set_option autoImplicit false

/-! # Adding a linear form preserves the four-input lower bound

Complement the three bits other than x. When x is zero we preserve
three-bit equality. When x is one we reverse majority. This adds x
to the answer. Iteration absorbs an arbitrary parity, up to phase.
-/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {a : Quad → Bool} {T : List (Quad → Bool)}

private def rev (t : Quad) : Quad := (W t,!A t,!B t,!C t)

theorem middle.rev_three (t : Quad) : middle (rev t) = xor (W t) (middle t) := by
  obtain ⟨w,x,y,z⟩ := t
  cases w
  · have eq (a b : Bool) : ((!a) == (!b)) = (a == b) := by cases a <;> cases b <;> rfl
    simp only [rev,W,A,B,C,X,Y,Z,middle.first,agree3,eq,Bool.false_xor]
  simp only [rev,W,A,B,C,X,Y,Z,middle.last,Bool.true_xor]
  have neg : major (!x) (!y) (!z) = !major x y z := by
    by_cases h : x = y
    · subst y; cases x <;> simp [major]
    rw [Bool.eq_not_of_ne h]
    cases y <;> simp [major]
  rw [neg]

def ByPhase (t : Quad → Quad) (a : Quad → Bool) : Prop :=
  ∃ c, ∀ x, a (t x) = xor c (a x)

theorem middle.toggle (ha : a ∈ quad) :
    ∃ t, (∀ r ∈ quad, ByPhase t r) ∧ (∀ x, a (t x) = a x) ∧
      ∀ x, middle (t x) = xor (a x) (middle x) := by
  classical
  let R := quad.erase a
  have hp : quad.Perm (a :: R) := List.perm_cons_erase ha
  obtain ⟨u,hu,eu⟩ := middle.symm _ hp
  obtain ⟨v,hv⟩ := quad_read (hp.length_eq.symm.trans rfl)
  have ev := middle.relabel hp hv
  obtain ⟨p,hp'⟩ := List.cons.inj hu
  obtain ⟨q,hq⟩ := List.cons.inj hv
  change a ∘ u = W at p
  change W ∘ v = a at q
  let t := u ∘ rev ∘ v
  have same (x) : a (t x) = a x :=
    (congrFun p (rev (v x))).trans (congrFun q x)
  refine ⟨t,?_,same,fun x => ?_⟩
  · intro r hr
    rcases List.mem_cons.mp (hp.mem_iff.mp hr) with rfl | hr
    · exact ⟨false,fun x => by simp [same]⟩
    have e : pull (u ∘ v) (a :: R) = a :: R := by
      have h := congrArg (pull v) hu
      rw [hv] at h
      simpa only [pull,List.map_map,Function.comp_def] using h
    have idr : r ∘ (u ∘ v) = r := by
      have eq := List.map_inj_left.mp
        (show (a :: R).map (fun a => a ∘ (u ∘ v)) = (a :: R).map id by simpa [pull] using e)
      exact eq r (List.mem_cons_of_mem _ hr)
    have rm : r ∘ u ∈ [A,B,C] := by rw [← hp'];exact List.mem_map_of_mem hr
    refine ⟨true,fun x => ?_⟩
    conv => rhs; rw [← congrFun idr x]
    change (r ∘ u) (rev (v x)) = xor true ((r ∘ u) (v x))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
    rcases rm with e | e | e <;> rw [e] <;> simp [rev,A,B,C,X,Y,Z]
  exact (congrFun eu _).trans ((middle.rev_three (v x)).trans (by
    rw [show W (v x) = a x from congrFun q x,show middle (v x) = middle x from congrFun ev x]))

theorem ByPhase.sum (t : Quad → Quad) (h : ∀ a ∈ T, ByPhase t a) :
    ByPhase t (product false T) := by
  induction T with
  | nil => exact ⟨false,fun _ => rfl⟩
  | cons a T ih =>
    obtain ⟨p,hp⟩ := h a List.mem_cons_self
    obtain ⟨q,hq⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    refine ⟨xor p q,fun x => ?_⟩
    have e := hq x
    simp only [product,List.foldr_cons,Bool.false_xor] at e ⊢
    rw [e,hp]
    simp [Bool.xor_left_comm,Bool.xor_comm]

theorem middle.translate (sub : T ⊆ quad) :
    ∃ t, (∀ a ∈ quad, ByPhase t a) ∧ ∃ c, ∀ x,
      xor (middle (t x)) (product false T (t x)) = xor c (middle x) := by
  induction T with
  | nil => exact ⟨id,fun _ _ => ⟨false,fun _ => (Bool.false_xor _).symm⟩,false,
      fun x => by simp [product]⟩
  | cons a T ih =>
    obtain ⟨ha,sub⟩ := List.cons_subset.mp sub
    obtain ⟨t,ht,c,he⟩ := ih sub
    obtain ⟨u,hu,ea,eq⟩ := middle.toggle ha
    obtain ⟨d,hd⟩ := ByPhase.sum u (T := T) (fun _ hm => hu _ (sub hm))
    refine ⟨u ∘ t,fun r hr => ?_,xor d c,fun x => ?_⟩
    · obtain ⟨p,hp⟩ := hu r hr
      obtain ⟨q,hq⟩ := ht r hr
      exact ⟨xor p q,fun x => by rw [Function.comp_apply,hp,hq,Bool.xor_assoc]⟩
    have split (t) : product false (a :: T) t = xor (a t) (product false T t) := by
      simp [product]
    rw [Function.comp_apply,split,eq,ea,hd,Bool.xor_assoc d c,← he]
    simp [Bool.xor_left_comm]

#print axioms middle.translate

theorem middle.origin (t : Quad) (h : five 4 false true t = true) :
    t = (false,false,false,false) := by
  obtain ⟨w,x,y,z⟩ := t
  cases w
  · change test4 true false false x y z = true at h
    rw [positive] at h
    simp [control,W,A,B,C,X,Y,Z] at h
    simp [h]
  change test4 true true true x y z = true at h
  rw [test4,fourSum.major] at h
  cases hm : major x y z <;> rw [hm] at h <;> contradiction

theorem middle.extra (sub : T ⊆ quad) (x : Quad) :
    sumTest true (product false T :: signedFive false) x =
      xor (middle x) (product false T x) := by
  have special (h : five 4 false true x = true) : product false T x = false := by
    rw [middle.origin x h]
    induction T with
    | nil => rfl
    | cons a T ih =>
      obtain ⟨ha,sub⟩ := List.cons_subset.mp sub
      have zero : a (false,false,false,false) = false := by
        simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> rfl
      have := ih sub
      simp only [product,List.foldr_cons,zero,Bool.false_xor] at this ⊢
      exact this
  unfold middle
  rw [← as_five,← as_five]
  rw [← as_five] at special
  cases h : product false T x
  · rw [Bool.eq_iff_iff]
    simp [sumTest,h,signZ]
    omega
  have no : sumTest true (signedFive false) x ≠ true := fun e =>
    Bool.false_ne_true ((special e).symm.trans h)
  simp [Bool.eq_false_iff.mpr no]
  simp [sumTest,h,signZ]
  omega

#print axioms middle.extra

end KnuthNet.Restriction
