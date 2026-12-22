import KnuthConjecture.Network.FiveGroup

set_option autoImplicit false

/-! # Fixing a member of the five-term relation -/

namespace KnuthNet.Restriction.Pentad

open KnuthMatrix KnuthChart

abbrev price := task false false

def put (b : Bool) (x : Quad) : Quint := (W x,b,x.2)

theorem read (b : Bool) : pull (put b) [Q,F,H,J] = quad := rfl

theorem put_zero : price ∘ put false = control true := by
  rw [← Control.control_sum]
  have dep : D false ∘ put false = Control.fourthBit false := by
    funext x
    simp [D,put,product,R,quad,Control.fourthBit,W,A,B,C]
  unfold price task
  rw [sumTest.pull]
  change sumTest false (W :: D false ∘ put false :: (fun _ => false) :: [A,B,C]) = _
  rw [dep]
  funext x
  rw [Bool.eq_iff_iff,sumTest,sumTest,decide_eq_true_iff,decide_eq_true_iff]
  simp [Control.fourIn,Control.group,signZ];omega

theorem put_one : Lower (price ∘ put true) quad 5 := by
  have form (x : Quad) : price (put true x) =
      (W x && !major (A x) (B x) (C x)) := by
    have dep : D false (put true x) = fourth true (A x) (B x) (C x) := by
      simp [D,put,product,R,quad,fourth,W,A,B,C]
    change decide ((0 + (signZ (W x) + (signZ (D false (put true x)) +
      (signZ true + (signZ (A x) + (signZ (B x) + (signZ (C x) + 0))))))) % 3 = 0) = _
    rw [dep,Int.add_zero,Int.add_left_comm (signZ true),Int.add_left_comm _ (signZ (A x))]
    have h := fourSum.major (A x) (B x) (C x)
    unfold fourSum at h
    generalize major (A x) (B x) (C x) = t at *
    generalize W x = w at *
    rw [Bool.eq_iff_iff,decide_eq_true_iff]
    cases t <;> cases w <;> simp [signZ] at * <;> omega
  apply Lower.fix (a := W) (R := [A,B,C]) _ .rfl (fun x : Trio => (true,x))
    ⟨true,fun _ => rfl⟩
  · apply Lower.sample id majority .rfl
    refine ⟨true,fun x => ?_⟩
    change price (put true (true,x)) = _
    rw [form,Bool.true_xor]
    rfl
  exact needs_control false false false Bool.false_ne_true

theorem data_hard : Hard Quad price E [Q,F,H,J] 6 :=
  ⟨put false,⟨false,fun _ => rfl⟩,by rw [put_zero,read];exact Control.six⟩

theorem all_hard : Hard Quad price (D false) [Q,E,F,H,J] 5 := by
  let t (x : Quad) := (W x,Control.fourthBit false x,x.2)
  have f : D false ∘ t = fun _ => false := by
    funext x
    simp [D,t,product,R,quad,Control.fourthBit,W,A,B,C]
  refine ⟨t,⟨false,congrFun f⟩,?_⟩
  have ans : price ∘ t = control true := by
    rw [← Control.control_sum]
    unfold price task
    rw [sumTest.pull]
    change sumTest false (W :: D false ∘ t :: Control.group false) = _
    rw [f]
    funext x
    rw [Bool.eq_iff_iff,sumTest,sumTest,decide_eq_true_iff,decide_eq_true_iff]
    simp [Control.fourIn,signZ];omega
  rw [ans]
  exact Control.five_cost

end KnuthNet.Restriction.Pentad
