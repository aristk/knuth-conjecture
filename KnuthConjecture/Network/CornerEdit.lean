import KnuthConjecture.Network.ReadFork
import KnuthConjecture.Network.ThreeInputs

set_option autoImplicit false

/-! # The cost of reversing a corner

If a restriction has one positive cell on a product of two pairs,
it fixes the operation at the root up to phases. For two leaves,
changing a singleton to the complement of the opposite singleton
needs changes on both branches and at the output. The opposite
corner and its two neighbours suffice on the second restriction.
-/

namespace KnuthNet.Restriction

variable {α : Type} {L R : List (α → Bool)} {a b c f : α → Bool} {k d : Nat}

def Rectangle (c f : α → Bool) (L R : List (α → Bool)) (e : Bool)
    (t : Bool → Bool → α) : Prop :=
  (∀ i j, c (t i j) = e) ∧ (∀ i j, f (t i j) = (i && j)) ∧
  (∀ i j x, x ∈ L → x (t i j) = x (t i true)) ∧
  (∀ i j x, x ∈ R → x (t i j) = x (t true j))

private theorem invert {w : Bool → Bool} (ne : w false ≠ w true) (b : Bool) :
    w (b == w true) = b := by
  by_cases e : b = w true
  · simp [e]
  rw [beq_eq_false_iff_ne.mpr e]
  exact (Bool.eq_not_of_ne ne).trans (Bool.eq_not_of_ne e).symm

theorem Fork.point {e : Bool} {t : Bool → Bool → α}
    (h : Fork c f L R k) (s : Rectangle c f L R e t) :
    ∃ (a b : α → Bool) (l r : Nat) (p : Bool),
      Tree c L l a ∧ Tree c R r b ∧ l+r ≤ k ∧ (p = true → l+r < k) ∧
      ∀ x, (a x && b x) = xor (p && xor (c x) e) (f x) := by
  obtain ⟨a,b,l,r,q,p,hl,hr,le,lt,op⟩ := h
  obtain ⟨same,test,left,right⟩ := s
  let u := fun i => a (t i true)
  let v := fun j => b (t true j)
  have cut (i j) : q (u i) (v j) = xor (p && e) (i && j) := by
    have val := op (t i j)
    rw [hl.agree (fun _ => (same i j).trans (same i true).symm) (left i j),
        hr.agree (fun _ => (same i j).trans (same true j).symm) (right i j), same, test] at val
    exact val
  have ne : u false ≠ u true := by
    intro eq
    have h := cut false true
    rw [eq,cut] at h
    have w := congrArg (xor (p && e)) h
    simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at w
    contradiction
  have ne' : v false ≠ v true := by
    intro eq
    have h := cut true false
    rw [eq,cut] at h
    have w := congrArg (xor (p && e)) h
    simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at w
    contradiction
  refine ⟨_,_,l,r,p,hl.map (fun x => x == u true),hr.map (fun x => x == v true),le,lt,
    fun x => ?_⟩
  have value := cut (a x == u true) (b x == v true)
  rw [invert ne, invert ne', op] at value
  have hh := congrArg (xor (p && e)) value
  simp only [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at hh
  rw [Bool.and_xor_distrib_left, Bool.xor_comm (p && c x)]
  exact hh.symm

private theorem two_fork (t : Tree c [a,b] k f) (h : Both c f) : Fork c f [a] [b] k := by
  obtain ⟨A,B,hp,ha,hb,v⟩ := t.split (by simp) h
  have len := hp.length_eq
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by omega : A.length = 1)
  rcases perm_two hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact v
  exact v.swap

theorem Tree.reverse_corner {t : Bool → Bool → α} (h : Tree c [a,b] k f)
    (size : k ≤ 2) (s : Rectangle c f [a] [b] false t)
    (x y z : α) (hx : c x = true) (hy : c y = true) (hz : c z = true)
    (ex : f x = false) (ey : f y = true) (ez : f z = true)
    (u : a x = a y) (v : b x = b z)
    (w : a x = a (t false false)) (r : b x = b (t false false)) : False := by
  have both : Both c f := by
    rintro (_|_)
    · exact ⟨t false false,t true true,s.1 _ _,s.1 _ _,by rw [s.2.1,s.2.1];decide⟩
    exact ⟨_,_,hx,hy,by rw [ex,ey];decide⟩
  obtain ⟨A,B,l,m,p,left,right,le,lt,e⟩ := (two_fork h both).point s
  have ax : A x = A y := left.single (fun _ => hx.trans hy.symm) u
  have bx : B x = B z := right.single (fun _ => hx.trans hz.symm) v
  have xx := e x
  have yy := e y
  have zz := e z
  rw [hx,ex] at xx
  rw [hy,ey,← ax] at yy
  rw [hz,ez,← bx] at zz
  cases p
  · simp at xx yy zz
    exact Bool.false_ne_true ((xx yy.1).symm.trans zz.2)
  simp at xx
  have notA : A (t false false) = false := by
    have no := e (t false true)
    have yes := e (t true true)
    rw [s.1,s.2.1,left.agree (fun _ => by rw [s.1,s.1]) (s.2.2.1 false false) |>.symm,
      right.agree (fun _ => by rw [s.1,s.1]) (s.2.2.2 false true)] at no
    rw [s.1,s.2.1] at yes
    simp at yes
    simpa [yes.2] using no
  have notB : B (t false false) = false := by
    have no := e (t true false)
    have yes := e (t true true)
    rw [s.1,s.2.1,left.agree (fun _ => by rw [s.1,s.1]) (s.2.2.1 true false),
      right.agree (fun _ => by rw [s.1,s.1]) (s.2.2.2 false false) |>.symm] at no
    rw [s.1,s.2.1] at yes
    simp at yes
    simpa [yes.1] using no
  have al : 0 < l := Nat.pos_of_ne_zero (fun eq => by
    have h := left.single (fun _ => by omega) w
    simp [xx.1,notA] at h)
  have bm : 0 < m := Nat.pos_of_ne_zero (fun eq => by
    have h := right.single (fun _ => by omega) r
    simp [xx.2,notB] at h)
  have := lt rfl
  omega

end KnuthNet.Restriction
