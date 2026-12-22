import KnuthConjecture.Network.CornerEdit
import KnuthConjecture.Network.Thin
import KnuthConjecture.Network.OddFive

set_option autoImplicit false

/-! # Two pairs on the odd section

After one 00 test has been formed, a repeated test must separate
a singleton on three inputs from weight one on an odd triple.
A second disjoint 00 test leads directly to the corner obstruction. -/

namespace KnuthNet.Restriction.Odd

theorem no_second (tree : Tree right [left,C] 2 one) : False := by
  let t (i j : Bool) : Quad := (false,xor i j,true,!j)
  have cut : Rectangle right one [left] [C] false t := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      simp [right,pair,corner,B,Y,t]
    · intro i j
      cases j <;> cases i <;> rfl
    · intro i j a ha
      obtain rfl := List.mem_singleton.mp ha
      cases j <;> cases i <;> rfl
    intro i j a ha
    obtain rfl := List.mem_singleton.mp ha
    rfl
  exact tree.reverse_corner (by decide) cut (true,false,false,true) (true,false,false,false)
    (false,false,false,true) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem no_first (fork : Fork left one [A] [B,C] 2) : False := by
  have fix (u v w) : left (true,u,v,w) = false := by simp [left,pair,corner,W]
  let t (i j : Bool) : Quad := (true,!i,!j,false)
  have cut : Rectangle left one [A] [B,C] false t := by
    refine ⟨fun _ _ => fix _ _ _,?_,?_,?_⟩
    · intro i j
      cases i <;> cases j <;> rfl
    · intro i j u hu
      obtain rfl := List.mem_singleton.mp hu
      rfl
    intro i j u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> rfl
  obtain ⟨a,b,l,r,p,ha,hb,le,lt,e⟩ := fork.point cut
  have data {x y : Quad} (hc : left x = left y) (hu : B x = B y) (hv : C x = C y) :
      b x = b y := hb.agree (fun _ => hc) (by
    intro u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption)
  have zero (u v w) : (a (true,u,v,w) && b (true,u,v,w)) = one (true,u,v,w) := by
    rw [e,fix _ _ _]
    simp
  have yes := Bool.and_eq_true_iff.mp (show (a (true,false,false,false) &&
      b (true,false,false,false)) = true from zero _ _ _)
  have base (i j) : b (true,false,!i,!j) = (i && j) := by
    have ax : a (true,false,!i,!j) = true :=
      (ha.single (x := (true,false,!i,!j)) (y := (true,false,false,false)) (fun _ => by rw [fix,fix]) rfl).trans yes.1
    have v := zero false (!i) (!j)
    rw [ax,Bool.true_and] at v
    rw [v]
    cases i <;> cases j <;> rfl
  let x : Quad := (false,true,true,true)
  have xx : (a x && b x) = p := by
    rw [e,show left x = true from rfl,show one x = false from rfl]
    simp
  cases p
  · have yes' (w : Quad) (h : left w = true) (u : one w = true) :
        a w = true ∧ b w = true := Bool.and_eq_true_iff.mp (by rw [e,h,u];rfl)
    have ax : a x = true := (ha.single (x := x) (y := (false,true,false,false)) (fun _ => rfl) rfl).trans
      (yes' _ rfl rfl).1
    rw [ax,Bool.true_and] at xx
    let s (i j : Bool) : Quad := (true,false,!i,!j)
    have rect : Rectangle left b [B] [C] false s := by
      refine ⟨fun _ _ => fix _ _ _,base,?_,?_⟩ <;>
        intro i j u hu <;> obtain rfl := List.mem_singleton.mp hu <;> rfl
    exact hb.reverse_corner (by omega) rect x (false,false,true,false) (false,false,false,true)
      rfl rfl rfl xx (yes' _ rfl rfl).2 (yes' _ rfl rfl).2 rfl rfl rfl rfl
  obtain ⟨ax,bx⟩ := Bool.and_eq_true_iff.mp xx
  have ax0 : a (true,true,false,false) = false := by
    have b0 := (data (x := (true,true,false,false)) (y := (true,false,false,false))
      rfl rfl rfl).trans yes.2
    have v := zero true false false
    rw [b0,Bool.and_true] at v
    exact v
  have al : 0 < l := Nat.pos_of_ne_zero (fun eq => by
    have h := ha.single (x := x) (y := (true,true,false,false)) (fun _ => by omega) rfl
    simp [ax,ax0] at h)
  have br : 0 < r := Nat.pos_of_ne_zero (fun eq => by
    have h := hb.agree (x := x) (y := (true,false,true,true)) (fun _ => by omega)
      (by intro u hu; simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
          rcases hu with rfl|rfl <;> rfl)
    exact Bool.false_ne_true ((base false false).symm.trans (h.symm.trans bx)))
  have := lt rfl
  omega

private theorem no_two (h : Thin one [right,left,C] [right]) : False := by
  cases h with
  | twice u p t =>
    obtain rfl := List.mem_singleton.mp u
    exact no_second (t.perm p.cons_inv.symm)
  | join p _ d _ _ =>
    have rows := perm_three p (Rows one) pair_rows pair_rows.swap right_rows right_rows.swap
      left_rows left_rows.swap
    exact rows _ d

private theorem next_pair (q : Bool → Bool → Bool) (op : Binary q)
    (det : Determines one (pair q A B :: [left,C]))
    (next : Thin one [pair q A B,left,C] [pair q A B]) : False := by
  have ne : q false false ≠ q true true :=
    distinct_at det (true,false,false,false) (true,true,true,false)
      (by simp [C,Z];rfl) (Ne.symm Bool.false_ne_true)
  rcases op.diagonal ne with rfl | rfl
  · have ne' : corner false false false false ≠ corner false false false true :=
      distinct_at det (true,false,false,false) (true,false,true,false)
        (by simp [C,Z];rfl) (Ne.symm Bool.false_ne_true)
    exact ne' rfl
  exact no_two next

theorem after_first (h : Thin one [left,A,B,C] [left]) : False := by
  have sym : Exchangeable one [last,W,A,B,C] := five_symm _ _
  have sub (T) (hp : [A,B,C].Perm T) :
      ∃ t, pull t T = [A,B,C] ∧ left ∘ t = left ∧ one ∘ t = one :=
    sym.after_pair (corner true true) hp
  cases h with
  | twice u p tree =>
    obtain rfl := List.mem_singleton.mp u
    have both : Both left one := by
      rintro (_|_)
      · exact ⟨(true,false,false,false),(true,true,false,false),rfl,rfl,Ne.symm Bool.false_ne_true⟩
      exact ⟨(false,true,false,false),(false,true,true,true),rfl,rfl,Ne.symm Bool.false_ne_true⟩
    obtain ⟨K,R,hp,hk,hr,v⟩ := (tree.perm p.cons_inv.symm).split (by decide) both
    have len := hp.length_eq
    simp only [List.length_cons,List.length_nil,List.length_append] at len
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (by omega : K.length = 1)
    obtain ⟨t,eq,e,ans⟩ := sub _ hp
    have hh : k ∘ t = A ∧ pull t R = [B,C] := List.cons.inj eq
    have vx : Fork (left ∘ t) (one ∘ t) [k ∘ t] (pull t R) 2 := v.pull t
    rw [e,ans,hh.1,hh.2] at vx
    exact no_first vx
  | @join _ _ R x y q p op det _ n =>
    have front (x T) (hp : [A,B,C].Perm (x :: T)) : Rows one left x T := by
      obtain ⟨t,eq,e,ans⟩ := sub _ hp
      have hh : x ∘ t = A ∧ pull t T = [B,C] := List.cons.inj eq
      apply Rows.sample t
      rw [ans,e,hh.1,hh.2]
      exact mixed
    rcases first_or_rest p with ⟨rfl,hp⟩ | ⟨rfl,hp⟩ | ⟨V,hp,ht⟩
    · exact front _ _ hp q det
    · exact (front _ _ hp).swap q det
    obtain ⟨t,eq,e,ans⟩ := sub _ hp
    have hh : x ∘ t = A ∧ y ∘ t = B ∧ pull t V = [C] := by
      obtain ⟨h,h'⟩ := List.cons.inj eq
      exact ⟨h,List.cons.inj h'⟩
    have he : pair q x y ∘ t = pair q A B := by
      change pair q (x ∘ t) (y ∘ t) = _
      rw [hh.1,hh.2.1]
    have np : Thin (one ∘ t) ((pair q x y ∘ t) :: (left ∘ t) :: pull t V) [pair q x y ∘ t] :=
      (n.perm (ht.cons _)).sample t
    have d : Determines (one ∘ t) ((pair q x y ∘ t) :: (left ∘ t) :: pull t V) :=
      (show Determines one (pair q x y :: left :: V) from
        fun i j u => det _ _ (fun _ hm => u _ ((ht.cons _).mem_iff.mp hm))).pull t
    rw [ans,he,e,hh.2.2] at np d
    exact next_pair q op d np

#print axioms after_first

end KnuthNet.Restriction.Odd
