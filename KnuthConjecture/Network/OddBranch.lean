import KnuthConjecture.Network.OddRoot

set_option autoImplicit false

/-! # A lone leaf cannot be a branch on the odd section

With one leaf on one side, both rows of the root operation must
transmit the other side. Removing the leaf therefore adds a unary
function of that bit to the answer. In the remaining triple no one
bit can summarize the pair: 00 and 11 differ, and only the mixed
pair changes the derivative in the third bit. -/

namespace KnuthNet.Restriction.Odd

private theorem no_row {a b : Quad → Bool} {l r : Nat}
    (ha : Tree last [A] l a) (hb : Tree last [B,C] r b)
    (q : Bool → Bool → Bool) (u : Bool → Bool)
    (test : ∀ x, last x = false → q (a x) (b x) = xor (u (W x)) (one x)) : False := by
  let x : Quad := (true,false,false,false)
  let y : Quad := (false,false,false,true)
  let z : Quad := (true,false,true,true)
  let x' : Quad := (false,true,false,false)
  let y' : Quad := (true,true,false,true)
  let z' : Quad := (false,true,true,true)
  have ex : q (a x) (b x) = !(u true) := by
    rw [test _ rfl,show one x = true from rfl,Bool.xor_true]; rfl
  have ey : q (a x) (b y) = !(u false) := by
    rw [ha.single (x := x) (y := y) (fun _ => rfl) rfl,test _ rfl,
      show one y = true from rfl,Bool.xor_true]; rfl
  have ez : q (a x) (b z) = u true := by
    rw [ha.single (x := x) (y := z) (fun _ => rfl) rfl,test _ rfl,
      show one z = false from rfl,Bool.xor_false]; rfl
  have ex' : q (a x') (b x) = !(u false) := by
    rw [hb.two (x := x) (y := x') (fun _ => rfl) rfl rfl,test _ rfl,
      show one x' = true from rfl,Bool.xor_true]; rfl
  have ey' : q (a x') (b y) = u true := by
    rw [ha.single (x := x') (y := y') (fun _ => rfl) rfl,
      hb.two (x := y) (y := y') (fun _ => rfl) rfl rfl,test _ rfl,
      show one y' = false from rfl,Bool.xor_false]; rfl
  have ez' : q (a x') (b z) = u false := by
    rw [ha.single (x := x') (y := z') (fun _ => rfl) rfl,
      hb.two (x := z) (y := z') (fun _ => rfl) rfl rfl,test _ rfl,
      show one z' = false from rfl,Bool.xor_false]; rfl
  have flip (w : Bool) : (!w) ≠ w := by cases w <;> decide
  rcases three_values b x y z with e|e|e
  · rw [e,ey] at ex
    rw [e,ey'] at ex'
    exact flip _ (ex.symm.trans ex'.symm)
  · rw [e,ez] at ex
    exact flip _ ex.symm
  rw [e,ez] at ey
  rw [e,ez'] at ey'
  exact flip _ (ey.symm.trans ey'.symm)

private theorem side_bit {a b : Quad → Bool} {l : Nat}
    (ha : Tree last [W] l a)
    (q : Bool → Bool → Bool) (p : Bool)
    (e : ∀ x, q (a x) (b x) = xor (p && last x) (one x)) (w : Bool)
    (x y : Quad) (hx : last x = false) (hy : last y = false)
    (wx : W x = w) (wy : W y = w) (ex : one x = true) (ey : one y = false) :
    ∃ d, ∀ z, last z = false → W z = w → b z = xor d (one z) := by
  have val (z) (hz : last z = false) (wz : W z = w) : q (a x) (b z) = one z := by
    rw [ha.single (x := x) (y := z) (fun _ => hx.trans hz.symm) (wx.trans wz.symm),
      e,hz,Bool.and_false,Bool.false_xor]
  have yes := (val x hx wx).trans ex
  have no := (val y hy wy).trans ey
  refine ⟨b y,fun z hz wz => ?_⟩
  have eq := val z hz wz
  have diff : b x ≠ b y := by
    intro h
    rw [h,no] at yes
    contradiction
  rcases three_values b x y z with h|h|h
  · exact (diff h).elim
  · rw [← h,yes] at eq
    rw [← h,← eq,Bool.xor_true]
    exact Bool.eq_not_of_ne diff
  rw [← h,no] at eq
  rw [← h,← eq,Bool.xor_false]

theorem lone (h : Fork last one [W] [A,B,C] 2) : False := by
  obtain ⟨a,b,l,r,q,p,ha,hb,_,_,e⟩ := h
  obtain ⟨d,hd⟩ := side_bit ha q p e false (false,true,false,false) (false,true,true,true)
    rfl rfl rfl rfl rfl rfl
  obtain ⟨k,hk⟩ := side_bit ha q p e true (true,false,false,false) (true,false,true,true)
    rfl rfl rfl rfl rfl rfl
  let u := fun w : Bool => if w then k else d
  have val (z) (hz : last z = false) : b z = xor (u (W z)) (one z) := by
    cases wz : W z
    · exact hd z hz wz
    exact hk z hz wz
  have both : Both last b := by
    intro s
    let x : Quad := (false,!s,false,false)
    let y : Quad := (false,!s,true,true)
    have hx : last x = s := by unfold x;cases s <;> rfl
    have hy : last y = s := by unfold y;cases s <;> rfl
    refine ⟨x,y,hx,hy,?_⟩
    intro he
    have ex := e x
    have ey := e y
    rw [ha.single (x := x) (y := y) (fun _ => hx.trans hy.symm) rfl,he,ey,hx,hy,
      show one x = true by unfold x;cases s <;> rfl,
      show one y = false by unfold y;cases s <;> rfl] at ex
    have eq := congrArg (xor (p && s)) ex
    simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at eq
    contradiction
  obtain ⟨K,R,hp,hl,hr,v⟩ := hb.split (by decide) both
  have len := hp.length_eq
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (by omega : K.length = 1)
  have sym : Exchangeable one [last,W,A,B,C] := five_symm _ _
  obtain ⟨t,eq,ans⟩ := sym _ ((hp.cons W).cons last)
  have hh : last ∘ t = last ∧ W ∘ t = W ∧ j ∘ t = A ∧ pull t R = [B,C] := by
    obtain ⟨x,y⟩ := List.cons.inj eq
    obtain ⟨z,w⟩ := List.cons.inj y
    exact ⟨x,z,List.cons.inj w⟩
  have vx : Fork (last ∘ t) (b ∘ t) [j ∘ t] (pull t R) r := v.pull t
  rw [hh.1,hh.2.2.1,hh.2.2.2] at vx
  obtain ⟨_,_,_,_,op,p',h₁,h₂,_,_,ee⟩ := vx
  apply no_row h₁ h₂ op u
  intro x hx
  rw [ee,hx,Bool.and_false,Bool.false_xor,Function.comp_apply,val (t x)
    ((congrFun hh.1 x).trans hx),show W (t x) = W x from congrFun hh.2.1 x,
    show one (t x) = one x from congrFun ans x]

end KnuthNet.Restriction.Odd
