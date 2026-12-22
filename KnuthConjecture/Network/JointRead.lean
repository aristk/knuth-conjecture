import KnuthConjecture.Network.FixedPair

set_option autoImplicit false

/-! # The first gate involving a free sign when all signs are available -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

theorem negative_rows (c) : Rows (neg c) Q V data := by
  intro q det
  have eq {a b d e : Bool} (h : q a b = q d e) (x : Bool) :
      neg c (a,b,x,x,x) = neg c (d,e,x,x,x) := by
    apply det
    intro l hl
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact h
    all_goals rfl
  rcases three_values (fun p : Bool × Bool => q p.1 p.2)
    (false,false) (false,true) (true,true) with h|h|h
  · have := eq h (!c)
    cases c <;> contradiction
  · have := eq h c
    cases c <;> contradiction
  have := eq h false
  cases c <;> contradiction

theorem two_free (p c) : Rows (task p c) Q V (last p :: data) := by
  have h : Rows (task p c) Q V data := by
    cases p
    · exact outside_rows c
    exact negative_rows c
  intro q det
  apply h q
  intro x y he
  apply det
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact he _ List.mem_cons_self
  rcases List.mem_cons.mp hl with rfl|hl
  · have e := he F (by simp [data])
    have k := he H (by simp [data])
    have z := he J (by simp [data])
    simp [last,product,data,e,k,z]
  exact he _ (List.mem_cons_of_mem _ hl)

def balance (p : Bool) (x : Quad) : Quint := (!fourth p (A x) (B x) (C x),x)

theorem opposite (p x) : Q (balance p x) = !last p (balance p x) := by
  simp [balance,Q,last,product,data,F,H,J,fourth]

theorem mixed_xor (p c) :
    Lower (task p c) (pair xor Q (last p) :: V :: data) (if c then 7 else 6) := by
  apply Lower.discard (balance p) ⟨true,fun x => by simp [pair,opposite]⟩
  have same : task p c ∘ balance p = sumTest c quad := by
    funext x
    simp only [Function.comp_apply,task,names,sumTest,List.map_cons,List.sum_cons,
      opposite,signZ_not]
    change decide ((_ + (-_ + (_ + (_ + _)))) % 3 = 0) = decide ((_ + (_ + _)) % 3 = 0)
    rw [Int.add_left_comm (signZ (V _)),← Int.add_assoc (-signZ _),Int.add_left_neg,
      Int.zero_add]
    rfl
  rw [same]
  apply projected_four
  change ∀ a ∈ quad, _
  intro l hl
  simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact Direct.bit 0
  · exact Direct.bit 1
  · exact Direct.bit 2
  exact Direct.bit 3

theorem sensitized (p c b) :
    ∃ x : Quad, last p (false,x) = b ∧ task p c (false,x) ≠ task p c (true,x) := by
  cases p
  · exact ⟨(false,!b,false,true),by simp [last,product,data,F,H,J,A,B,C,X,Y,Z],mixed_words c _⟩
  refine ⟨(c || b,!b,!b,!b),by simp [last,product,data,F,H,J,A,B,C,X,Y,Z],?_⟩
  change neg c _ ≠ neg c _
  rw [formula,formula]
  cases c <;> cases b <;> intro e <;> contradiction

theorem mixed_join (p c) : Join (task p c) Q (last p) (V :: data) (if c then 7 else 6) := by
  intro q hq det
  rcases hq with rfl|⟨a,b,rfl⟩
  · exact mixed_xor p c
  obtain ⟨x,e,ne⟩ := sensitized p c b
  apply ne.elim
  apply det
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · have e' : last p (true,x) = b := e
    simp [pair,corner,e,e']
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (show l ∈ pull (@Prod.snd Bool Quad) quad from hl)
  rfl

end KnuthNet.Restriction.Block
