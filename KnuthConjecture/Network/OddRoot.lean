import KnuthConjecture.Network.OddTerminal

set_option autoImplicit false

/-! # The two-by-two split for weight one

At a one on the repeated input the two diagonal pairs give a
rectangle with a single accepting point. On the other restriction
the two mixed pairs supply the corner obstruction on each side.
-/

namespace KnuthNet.Restriction
variable {α : Type} {L : List (α → Bool)} {a b c f : α → Bool} {k : Nat}

theorem Tree.flip (h : Tree c L k f) : Tree (fun x => !c x) L k f := by
  induction h with
  | leaf => exact .leaf _ _
  | mark u =>
    have e : u ∘ c = (fun x => u !x) ∘ (fun x => !c x) := by
      funext x
      simp
    rw [e]
    exact .mark _
  | fork q _ _ p ih jh => exact .fork q ih jh p

theorem Tree.two (t : Tree c [a,b] k f) {x y : α}
    (ctrl : 0 < k → c x = c y) (u : a x = a y) (v : b x = b y) : f x = f y :=
  t.agree ctrl (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> assumption)

private theorem side (h : Tree c [a,b] k f) (le : k ≤ 2)
    (t : Bool → Bool → α) (hc : ∀ i j, c (t i j) = true)
    (ha : ∀ i j, a (t i j) = i) (hb : ∀ i j, b (t i j) = j)
    (yes : f (t false false) = true) (no : f (t true true) = false)
    (x y z : α) (cx : c x = false) (cy : c y = false) (cz : c z = false)
    (ax : a x = true) (bx : b x = true) (ay : a y = true) (bz : b z = true)
    (ex : f x = false) (ey : f y = true) (ez : f z = true) :
    ∃ i, f (t i (!i)) = true := by
  apply Classical.byContradiction
  intro hn
  have mixed (i) : f (t i (!i)) = false := Bool.eq_false_iff.mpr (fun e => hn ⟨i,e⟩)
  have cut : Rectangle (fun v => !c v) f [a] [b] false (fun i j => t (!i) (!j)) := by
    refine ⟨by simp [hc],?_,?_,?_⟩
    · rintro (_|_) (_|_)
      · exact no
      · exact mixed true
      · exact mixed false
      exact yes
    · intro i j w hw
      obtain rfl := List.mem_singleton.mp hw
      simp only [ha]
    intro i j w hw
    obtain rfl := List.mem_singleton.mp hw
    simp only [hb]
  exact h.flip.reverse_corner le cut x y z (by simp [cx]) (by simp [cy]) (by simp [cz])
    ex ey ez (ax.trans ay.symm) (bx.trans bz.symm) (ax.trans (ha _ _).symm)
    (bx.trans (hb _ _).symm)

namespace Odd

private def diag (i j : Bool) : Quad := (i,j,i,j)

private theorem diag_fix (i j) : last (diag i j) = true := by
  cases i <;> cases j <;> rfl

theorem two_pairs (h : Fork last one [W,A] [B,C] 2) : False := by
  let t (i j : Bool) : Quad := (!i,!i,!j,!j)
  have cut : Rectangle last one [W,A] [B,C] true t := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      cases i <;> cases j <;> rfl
    · intro i j
      cases i <;> cases j <;> rfl
    all_goals
      intro i j u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl <;> rfl
  obtain ⟨a,b,l,r,p,ha,hb,le,lt,e⟩ := h.point cut
  have yes : a (diag false false) = true ∧ b (diag false false) = true :=
    Bool.and_eq_true_iff.mp (by rw [e,diag_fix,Bool.xor_self,Bool.and_false,Bool.false_xor];rfl)
  have noA : a (diag true true) = false := by
    have v := e (t false true)
    rw [cut.1,cut.2.1,ha.two (y := diag true true) (fun _ => cut.1 _ _ |>.trans
      (diag_fix _ _).symm) rfl rfl,hb.two (y := diag false false) (fun _ => cut.1 _ _ |>.trans
      (diag_fix _ _).symm) rfl rfl] at v
    simpa [yes.2] using v
  have noB : b (diag true true) = false := by
    have v := e (t true false)
    rw [cut.1,cut.2.1,ha.two (y := diag false false) (fun _ => cut.1 _ _ |>.trans
      (diag_fix _ _).symm) rfl rfl,hb.two (y := diag true true) (fun _ => cut.1 _ _ |>.trans
      (diag_fix _ _).symm) rfl rfl] at v
    simpa [yes.1] using v
  let x : Quad := (true,true,true,false)
  let y : Quad := (true,false,true,true)
  cases p
  · have use (w) (val : one w = true) : a w = true ∧ b w = true :=
      Bool.and_eq_true_iff.mp (by rw [e,val];rfl)
    have ax : a x = false := by
      have u := (hb.two (x := x) (y := (false,false,true,false)) (fun _ => rfl) rfl rfl).trans
        (use _ rfl).2
      have v := e x
      rw [u,Bool.and_true] at v
      exact v
    have by' : b y = false := by
      have u := (ha.two (x := y) (y := (true,false,false,false)) (fun _ => rfl) rfl rfl).trans
        (use _ rfl).1
      have v := e y
      rw [u,Bool.true_and] at v
      exact v
    obtain ⟨i,hi⟩ := side ha (by omega) diag diag_fix (fun _ _ => rfl) (fun _ _ => rfl)
      yes.1 noA x (true,false,false,false) (false,true,false,false)
      rfl rfl rfl rfl rfl rfl rfl ax (use _ rfl).1 (use _ rfl).1
    obtain ⟨j,hj⟩ := side hb (by omega) diag diag_fix (fun _ _ => rfl) (fun _ _ => rfl)
      yes.2 noB y (false,false,true,false) (false,false,false,true)
      rfl rfl rfl rfl rfl rfl rfl by' (use _ rfl).2 (use _ rfl).2
    let w : Quad := (i,!i,j,!j)
    have fix : last w = true := by unfold w; cases i <;> cases j <;> rfl
    have bad : one w = false := by unfold w; cases i <;> cases j <;> rfl
    have v := e w
    rw [ha.two (y := diag i (!i)) (fun _ => fix.trans (diag_fix _ _).symm) rfl rfl,
        hb.two (y := diag j (!j)) (fun _ => fix.trans (diag_fix _ _).symm) rfl rfl,
        hi,hj,bad] at v
    contradiction
  have ax : a x = true := (Bool.and_eq_true_iff.mp (show (a x && b x) = true by rw [e];rfl)).1
  have by' : b y = true := (Bool.and_eq_true_iff.mp (show (a y && b y) = true by rw [e];rfl)).2
  have al : 0 < l := Nat.pos_of_ne_zero (fun eq => by
    have h := ha.two (x := x) (y := diag true true) (fun _ => by omega) rfl rfl
    simp [ax,noA] at h)
  have br : 0 < r := Nat.pos_of_ne_zero (fun eq => by
    have h := hb.two (x := y) (y := diag true true) (fun _ => by omega) rfl rfl
    simp [by',noB] at h)
  have := lt rfl
  omega

end Odd
end KnuthNet.Restriction
