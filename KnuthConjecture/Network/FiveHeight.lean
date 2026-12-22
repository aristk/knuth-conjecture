import KnuthConjecture.Network.FiveRelated

set_option autoImplicit false

/-! # The two types of private pair in a five-term relation -/

namespace KnuthNet.Restriction.Pentad

open KnuthMatrix KnuthChart

theorem mixed : Rows price Q E [F,H,J] := by
  intro q h
  have x : q false false ≠ q false true :=
    distinct_at h (false,false,false,false,false) (false,true,false,false,false)
      (by simp [F,H,J,R,A,B,C,X,Y,Z]) (Ne.symm Bool.false_ne_true)
  have y : q false false ≠ q true false :=
    distinct_at h (false,false,false,false,false) (true,false,false,false,false)
      (by simp [F,H,J,R]) (Ne.symm Bool.false_ne_true)
  have z : q false true ≠ q true false :=
    distinct_at h (false,true,true,false,false) (true,false,true,false,false)
      (by simp [F,H,J,R,A,B,C,X,Y,Z]) Bool.false_ne_true
  exact three_ne x y z

theorem internal : Rows price E F [Q,H,J] := by
  intro q h
  have x : q false false ≠ q false true :=
    distinct_at h (false,false,false,false,false) (false,false,true,false,false)
      (by simp [Q,H,J,R,B,C,Y,Z]) (Ne.symm Bool.false_ne_true)
  have y : q false false ≠ q true true :=
    distinct_at h (false,false,false,false,false) (false,true,true,false,false)
      (by simp [Q,H,J,R,B,C,Y,Z]) (Ne.symm Bool.false_ne_true)
  have z : q false true ≠ q true true :=
    distinct_at h (true,false,true,true,false) (true,true,true,true,false)
      (by simp [Q,H,J,R,B,C,Y,Z]) (Ne.symm Bool.false_ne_true)
  exact three_ne x y z

theorem free : Lower price quint 8 := by
  have sym := free_symm false false
  have ess := essential_control sym mixed
  exact by_cofactor (ess.changes (by decide)) (by decide) ess.missing
    (sym.hard (outside_data false false (.inr rfl)) data_hard)
    (join_control sym mixed.join internal.join)

theorem internal_all : Join price (D false) E [Q,F,H,J] 6 := by
  intro q h det
  have ne : q false false ≠ q true true :=
    distinct_at det (false,false,false,false,false) (false,true,false,false,false)
      (by simp [Q,F,H,J,R,A,B,C,X,Y,Z]) (Ne.symm Bool.false_ne_true)
  have enough (b) : Lower price (pair (corner b b) (D false) E :: [Q,F,H,J]) 6 := by
    apply Lower.fix (a := pair (corner b b) (D false) E) (R := [Q,F,H,J]) _ .rfl (put b)
      ⟨false,fun x => by simp [pair,corner,E,W,R,put]⟩
    · rw [read]
      cases b
      · rw [put_zero];exact Control.six.weaken (by decide)
      exact put_one
    intro eq
    have := eq (false,false,false,false,false) (false,true,false,false,false)
      (by simp [Q,F,H,J,R,A,B,C,X,Y,Z])
    contradiction
  rcases h.diagonal ne with rfl|rfl <;> exact enough _

theorem mixed_all : Join price Q (D false) data 6 := by
  intro q h det
  rcases h with rfl|⟨a,b,rfl⟩
  · let t (x : Quad) := (product false quad x,x)
    apply Lower.discard t
    · exact ⟨false,fun x => by simp [pair,Q,t,D,R]⟩
    have e : price ∘ t = Odd.one := by
      rw [Odd.one,← as_five]
      funext x
      have neg : product true quad x = !product false quad x := by simp [product]
      rw [Function.comp_apply,price,task,Bool.eq_iff_iff,sumTest,sumTest,
        decide_eq_true_iff,decide_eq_true_iff]
      simp only [all,data,signedFive,List.map_cons,List.sum_cons,Q,D,R,t,neg,
        signZ_not,E,F,H,J,Bool.false_eq_true,ite_false]
      unfold quad at *
      cases he : product false [W,A,B,C] x <;> simp [signZ,he] <;> omega
    rw [e]
    exact Odd.seven.weaken (by decide)
  have eq (w) : D false (w,b,false,false,false) = b := by
    simp [D,R,product,quad,W,A,B,C,X,Y,Z]
  have e := det (false,b,false,false,false) (true,b,false,false,false)
    (by simp [pair,corner,eq,data,E,F,H,J,R])
  cases b <;> contradiction

theorem full : Lower price (Q :: all false) 7 := by
  have sym := all_symm false false
  exact by_cofactor free.changes (by decide)
    (sym.missing (outside_changes false false (.inr rfl)) (free.weaken (by decide)))
    (sym.hard (outside_all false false (.inr rfl)) all_hard)
    (join_control sym mixed_all internal_all)

#print axioms free
#print axioms full

end KnuthNet.Restriction.Pentad
