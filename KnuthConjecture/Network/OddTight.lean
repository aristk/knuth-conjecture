import KnuthConjecture.Network.OddBranch

set_option autoImplicit false

/-! # Weight one on five bits of odd parity requires six gates -/

namespace KnuthNet.Restriction.Odd

theorem repeated (tree : Tree last quad 2 one) : False := by
  have both : Both last one := by
    rintro (_|_)
    · exact ⟨(true,false,false,false),(true,true,true,false),rfl,rfl,Ne.symm Bool.false_ne_true⟩
    exact ⟨(false,false,false,false),(true,true,false,false),rfl,rfl,Ne.symm Bool.false_ne_true⟩
  obtain ⟨L,R,hp,hl,hr,v⟩ := tree.split (by decide) both
  have len := hp.length_eq
  simp only [quad,List.length_cons,List.length_nil,List.length_append] at len
  have sym : Exchangeable one (last :: quad) := five_symm _ _
  obtain ⟨t,eq,ans⟩ := sym _ (hp.cons last)
  have he : last ∘ t = last ∧ pull t L ++ pull t R = quad := by
    obtain ⟨h,k⟩ := List.cons.inj eq
    rw [List.map_append] at k
    exact ⟨h,k⟩
  have vt := v.pull t
  rw [ans,he.1] at vt
  have s : (pull t L).length = L.length := by simp [pull]
  have z := he.2
  unfold quad at z
  match h : pull t L with
  | [] => rw [h] at s; simp at s;omega
  | [i] =>
    rw [h] at z vt
    obtain ⟨rfl,e⟩ := List.cons.inj z
    change pull t R = [A,B,C] at e
    rw [e] at vt
    exact lone vt
  | [i,j] =>
    rw [h] at z vt
    obtain ⟨rfl,e⟩ := List.cons.inj z
    obtain ⟨rfl,rest⟩ := List.cons.inj e
    change pull t R = [B,C] at rest
    rw [rest] at vt
    exact two_pairs vt
  | _ :: _ :: _ :: _ =>
    rw [h] at s; simp only [List.length_cons] at s;omega

private theorem join_first {q : Bool → Bool → Bool}
    (op : Binary q) (det : Determines one [pair q last W,A,B,C])
    (price : ¬Lower one [pair q last W,A,B,C] 5)
    (next : Thin one [pair q last W,A,B,C] [pair q last W]) : False := by
  have ne : q false false ≠ q true true :=
    distinct_at det (false,true,false,false) (true,true,false,false)
      (by simp [A,B,C,X,Y,Z]) (Ne.symm Bool.false_ne_true)
  rcases op.diagonal ne with rfl | rfl
  · apply price
    refine Lower.fix ?_ .rfl (fun t : Trio => (false,t))
      ⟨false,fun t => by simp [pair,corner,W]⟩ (negative false false (.inl rfl))
    intro d
    exact Ne.symm Bool.false_ne_true
      (d (false,true,false,false) (true,true,false,false) (by simp [A,B,C,X,Y,Z]))
  exact after_first next

theorem six : Lower one (signedFive true) 6 := by
  have sym : Exchangeable one [last,W,A,B,C] := five_symm _ _
  apply by_thin (L := [last,W,A,B,C]) (by decide)
    (sym.miss (odd_four false)) (odd_five false)
  intro h
  cases h with
  | @twice _ _ R x _ hp tree =>
    obtain ⟨t,e,ans⟩ := sym _ hp
    have eq : x ∘ t = last ∧ pull t R = quad := List.cons.inj e
    have hh := tree.pull t
    rw [eq.1,eq.2,ans] at hh
    exact repeated hh
  | @join _ _ R x y q hp op det price next =>
    obtain ⟨t,e,ans⟩ := sym _ hp
    have eq : x ∘ t = last ∧ y ∘ t = W ∧ pull t R = [A,B,C] := by
      obtain ⟨u,v⟩ := List.cons.inj e
      exact ⟨u,List.cons.inj v⟩
    have he : pair q x y ∘ t = pair q last W := by
      change pair q (x ∘ t) (y ∘ t) = _
      rw [eq.1,eq.2.1]
    have d : Determines (one ∘ t) ((pair q x y ∘ t) :: pull t R) := det.pull t
    have n : Thin (one ∘ t) ((pair q x y ∘ t) :: pull t R) [pair q x y ∘ t] := next.sample t
    rw [ans,he,eq.2.2] at d n
    refine join_first op d (fun l => price ?_) n
    apply Lower.of_pull t
    change Lower (one ∘ t) ((pair q x y ∘ t) :: pull t R) _
    rw [ans,he,eq.2.2]
    have len : R.length = 3 := Nat.succ.inj (Nat.succ.inj hp.length_eq.symm)
    rw [len]
    exact l

#print axioms six

end KnuthNet.Restriction.Odd
