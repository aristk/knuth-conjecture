import KnuthConjecture.Network.QuartetCase
import KnuthConjecture.Network.ControlFull
import KnuthConjecture.Network.SwitchZero

set_option autoImplicit false

/-! # Restrictions of the positive quartet -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def pos (c : Bool) := task false c

def side (c : Bool) (x : Quad) : Quint := (false,if c then opposite x else x)

theorem side_zero : pos false ∘ side false = control true := by
  rw [← Control.control_sum]
  funext x
  change decide ((0 + (signZ false + _ : Int)) % 3 = 0) = _
  rw [Int.zero_add]
  rfl

theorem side_one : pos true ∘ side true = control true := by
  rw [← Control.control_sum]
  have rev : pull (side true) (V :: last false :: data) = negList (Control.fourIn false) := by
    have d : last false ∘ side true = fun x => !Control.fourthBit false x := by
      funext x
      simp [last,product,data,F,H,J,side,opposite,A,B,C,X,Y,Z,Control.fourthBit]
    change V ∘ side true :: last false ∘ side true :: pull (side true) data = _
    rw [d]
    rfl
  rw [pos,task,sumTest.pull]
  change sumTest true ((fun _ => false) :: pull (side true) (V :: last false :: data)) = _
  rw [rev]
  funext x
  rw [Bool.eq_iff_iff,sumTest,sumTest,decide_eq_true_iff,decide_eq_true_iff,List.map_cons,
    List.sum_cons,negList.sum]
  simp [signZ]
  omega

theorem zero_price (c) : Lower (pos c ∘ side c) (pull (side c) (V :: data)) 6 := by
  cases c
  · rw [side_zero]
    exact Control.six
  rw [side_one]
  exact Control.six.all_neg

theorem mixed_words (c x) :
    pos c (false,false,x,false,true) ≠ pos c (true,false,x,false,true) := by
  have eq : agree3 x false true = false := by simp [agree3]
  unfold pos
  rw [score,score,fourSum.positive,eq]
  cases c
  · exact Bool.false_ne_true
  exact Ne.symm Bool.false_ne_true

theorem pos_ess (c) : Essential (pos c) quint := by
  apply Essential.cons (f := pos c) (a := Q) (R := V :: data) _
    (side c) ⟨false,fun _ => rfl⟩
  · cases c
    · rw [side_zero]
      exact control_essential true
    rw [side_one]
    change Essential (control true) (negList quad)
    intro a L h det
    have pm := h.map (fun x => fun i => !(x i))
    have step : quad.Perm ((fun i => !(a i)) :: negList L) := by
      simp [negList,List.map_map,Function.comp_def] at pm
      exact pm
    apply control_essential true _ _ step
    exact fun x y h => det x y (fun l m => by
      have := h (fun i => !(l i)) (List.mem_map_of_mem m)
      simpa using this)
  intro det
  apply mixed_words c false
  apply det
  intro l m
  have mem : l ∈ pull (@Prod.snd Bool Quad) quad := m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem seven_or_more (c) : Lower (pos c) quint 7 :=
  Lower.fix ((pos_ess c) Q (V :: data) .rfl) .rfl (side c) ⟨false,fun _ => rfl⟩ (zero_price c)

end KnuthNet.Restriction.Block
