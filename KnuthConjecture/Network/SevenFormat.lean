import KnuthConjecture.Network.SevenJoint

set_option autoImplicit false

/-! # A private variable in a product or an exceptional equality face -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {k : Int} {P R : Extra} {L T S : List Nat} {x y i j a b d : Nat} {e : Bool}

def Separate (L : List Nat) (P R : Extra) :=
  ∃ x y T, L.Perm (x::y::T) ∧ P.vars.Perm [x,y] ∧ R.has y = false

/-- At x=e the two extra signs are -yab and abd, and the remaining bias is zero.
Their dependence on x is still arbitrary. -/
structure Exception (k : Int) (e : Bool) (p q : Word) : Prop where
  plain : p.v = true
  absent : q.v = false
  zero : (k + signZ e) % 3 = 0
  first : p.side e = ⟨true,true,true,false⟩
  second : q.side e = ⟨false,true,true,true⟩

def Exceptional (k : Int) :=
  ∃ p q e, Exception k e p q ∧ Cheap (test k p q)

/-- Put the variables occurring in the chosen character first. -/
theorem Problem.sort (h : Problem k L P R) (pm : L.Perm (x :: y :: T)) (r : Extra) :
    ∃ a b d, T.Perm [a,b,d] ∧ (r.has b = true → r.has a = true) ∧
      (r.has d = true → r.has b = true) := by
  let S := T.filter r.has
  let J := T.filter (fun t => !r.has t)
  have both : T.Perm (S ++ J) := (List.filter_append_perm r.has T).symm
  have order : (S ++ J).Pairwise (fun i j => r.has j = true → r.has i = true) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_iff_getElem.mpr ?_,
      List.pairwise_iff_getElem.mpr ?_,fun _ m _ _ _ => (List.mem_filter.mp m).2⟩
    · intro i j hi hj lt _
      exact (List.mem_filter.mp (List.getElem_mem hi : S[i] ∈ S)).2
    intro i j hi hj lt ej
    have := (List.mem_filter.mp (List.getElem_mem hj : J[j] ∈ J)).2
    simp [ej] at this
  obtain ⟨a,b,d,eq⟩ := h.trio (pm.trans ((both.cons _).cons _))
  rw [eq] at both order
  exact ⟨a,b,d,both,(List.pairwise_cons.mp order).1 _ List.mem_cons_self,
    (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 _ List.mem_cons_self⟩

theorem Fits.only (h : Fits P L) (pm : L.Perm [x,y,a,b,d])
    (ha : P.has a = false) (hb : P.has b = false) (hd : P.has d = false) :
    P.vars.Perm [x,y] := by
  apply h.pair
  intro t ht
  have used : P.has t = true := List.contains_iff_mem.mpr ht
  have mem := pm.subset (h.sub ht)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  rcases mem with e|e|rfl|rfl|rfl
  · exact .inl e
  · exact .inr e
  all_goals simp [ha,hb,hd] at used

theorem Problem.distinct (h : Problem k L P R) (pm : L.Perm [x,y,a,b,d])
    (kill : Blocks (answer k L P R) x e [a,b,d]) :
    P.has y ≠ R.has y := by
  have eq := (h.display pm).2 e kill
  intro he
  cases hy : P.has y
  · exact Triple.always (k + signZ e) (eq.neither hy (he.symm.trans hy))
  have tx := eq.both hy (he.symm.trans hy)
  have pl := Triple.rigid (k + signZ e) (fun u v w z => (tx u v w z).1)
  have pr := Triple.rigid (k + signZ e) (fun u v w z => (tx u v w z).2)
  exact h.diff ((h.left.only pm pl.1 pl.2.1 pl.2.2).trans
    (h.right.only pm pr.1 pr.2.1 pr.2.2).symm)

theorem Problem.red (h : Problem k L P R) (pm : L.Perm (x::y::T))
    (kill : Blocks (answer k L P R) x e T) (hy : P.has y = true) (ny : R.has y = false) :
    Separate L P R ∨ Separate L R P ∨ Exceptional k := by
  obtain ⟨a,b,d,perm,ab,bd⟩ := h.sort pm P
  have lab := pm.trans ((perm.cons _).cons _)
  have cut : Blocks (answer k L P R) x e [a,b,d] :=
    fun s t es et eq => kill s t es et (fun i hi => eq i (perm.subset hi))
  obtain ⟨cheap,ignore⟩ := h.display lab
  let p := P.word x y a b d
  let q := R.word x y a b d
  have c : Cancels (k + signZ e) (p.side e) (q.side e) := (ignore _ cut).one hy ny
  by_cases ha : P.has a = true
  · by_cases hb : P.has b = true
    · have hd : P.has d = false := Bool.eq_false_iff.mpr (fun k => c.all ha hb k)
      obtain ⟨ph,bal,other⟩ := c.two ha hb hd
      rcases other with other|other
      · have pp : L.Perm [x,d,y,a,b] := lab.trans
          ((List.perm_middle (a := d) (l₁ := [y,a,b]) (l₂ := [])).cons _)
        exact .inr (.inl ⟨_,_,_,pp,h.right.only pp ny (congrArg Triple.a other)
          (congrArg Triple.b other),hd⟩)
      have left : p.side e = ⟨true,true,true,false⟩ := by
        change (p.side e).phase = true at ph
        change (p.side e).a = true at ha
        change (p.side e).b = true at hb
        change (p.side e).d = false at hd
        exact (show p.side e = ⟨(p.side e).phase,(p.side e).a,(p.side e).b,(p.side e).d⟩
          from rfl).trans (by rw [ph,ha,hb,hd])
      exact .inr (.inr ⟨p,q,e,⟨hy,ny,bal,left,other⟩,cheap⟩)
    exact (c.single ha (Bool.eq_false_iff.mpr hb) (Bool.eq_false_iff.mpr (mt bd hb))).elim
  have nb := mt ab ha
  exact .inl ⟨_,_,_,pm,h.left.only lab (Bool.eq_false_iff.mpr ha)
    (Bool.eq_false_iff.mpr nb) (Bool.eq_false_iff.mpr (mt bd nb)),ny⟩

theorem Problem.reduce (h : Problem k L P R) (moves : Moves (answer k L P R) (L.map coord)) :
    Separate L P R ∨ Separate L R P ∨ Exceptional k := by
  obtain ⟨x,y,T,e,pm,kill⟩ := h.fast.block moves
  obtain ⟨a,b,d,rfl⟩ := h.trio pm
  have ne := h.distinct pm kill
  by_cases hy : P.has y = true
  · exact h.red pm kill hy (by rw [Bool.eq_not_of_ne ne.symm,hy];rfl)
  have eq : answer k L R P = answer k L P R := by
    funext t
    rw [answer,answer,Int.add_right_comm _ (signZ (R.val _))]
  have left : R.has y = true := by rw [Bool.eq_not_of_ne ne.symm,Bool.eq_false_iff.mpr hy];rfl
  rcases h.swap.red pm (eq.symm ▸ kill) left (Bool.eq_false_iff.mpr hy) with t|t|t
  · exact .inr (.inl t)
  · exact .inl t
  exact .inr (.inr t)

#print axioms Problem.reduce

end KnuthNet.Seven
