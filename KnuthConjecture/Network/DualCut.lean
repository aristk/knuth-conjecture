import KnuthConjecture.Network.DiagonalRoot

set_option autoImplicit false

/-! # Choosing phases for the two branches -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t : Signal} {x : TB} {u : Bool → Bool}

def turn (p : Bool) (a : Signal) : Signal := (xor p ∘ a.1,xor p ∘ a.2)

theorem cuts_phase (p : Bool) (x : TB) : EqualCuts x (xor p ∘ x) := by
  intro i j
  simp only [Function.comp_apply]
  exact ⟨congrArg (xor _),fun h => by simpa using congrArg (xor p) h⟩

theorem Tap.turn_from (h : Tap E a b) (p : Bool) : Tap E (turn p a) b := by
  obtain ⟨r,s,e,c,k⟩ := h
  refine ⟨r ∘ xor p,s ∘ xor p,?_,?_,k.imp (congrArg (· ∘ xor p))
    (fun h => h.move (cuts_phase _ _))⟩
  · funext i; simp [e,turn]
  funext i; simp [c,turn]

theorem Gate.turn_all (h : Gate E a b d) (p q r : Bool) :
    Gate E (turn p a) (turn q b) (turn r d) := by
  obtain ⟨_,_,f,i,j,e,k⟩ := h
  exact ⟨_,_,fun x y => xor r (f x y),i.turn_from p,j.turn_from q,
    congrArg (xor r ∘ ·) e,congrArg (xor r ∘ ·) k⟩

def invert (p : Bool) (x : Trio) : Trio := (xor p (X x),xor p (Y x),xor p (Z x))

def rotate (p q : Bool) (a : Signal) := turn q (reindex (invert p) a)

theorem rotate_basic (p : Bool) (m : x ∈ trio) : rotate p p (same x) = same x := by
  have e : x ∘ invert p = xor p ∘ x := by
    simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> rfl
  exact Prod.ext (funext fun i => by simp [rotate,turn,reindex,same,e])
    (funext fun i => by simp [rotate,turn,reindex,same,e])

theorem turn_zero (a : Signal) : turn false a = a := by
  exact Prod.ext (funext fun i => by simp [turn]) (funext fun i => by simp [turn])

theorem From.twist (h : From E (plane t) b) (p r s : Bool) :
    From (reprice (invert p) E) (plane (rotate p r t)) (rotate p s b) := by
  have v (a : Signal) (m : a ∈ plane t) : ∃ q, rotate p q a ∈ plane (rotate p r t) := by
    simp only [plane,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨r,List.mem_cons_self⟩
    · exact ⟨p,by rw [rotate_basic p (by simp [trio])];simp [plane]⟩
    exact ⟨p,by rw [rotate_basic p (by simp [trio])];simp [plane]⟩
  obtain ⟨a,ma,z,mz,g⟩ := h
  obtain ⟨q,hq⟩ := v a ma
  obtain ⟨l,hl⟩ := v z mz
  exact ⟨_,hq,_,hl,(g.reindexing _).turn_all q l s⟩

def adjust (b : Bool) (u : Bool → Bool) (j : Bool) := xor b (u (xor b j))

theorem May.adjusted (h : May E x u) (m : Trio → Trio) (p : Bool) :
    May (reprice m E) (xor p ∘ x ∘ m) (adjust p u) := by
  rcases h with rfl|⟨a,ha,he⟩
  · exact .inl (funext fun i => by simp [adjust])
  have e : Paid (reprice m E) (x ∘ m) := ⟨_,List.mem_map_of_mem ha,fun i j => he (m i) (m j)⟩
  exact .inr (e.move (cuts_phase _ _))

theorem maj.selfdual (p : Bool) : xor p ∘ maj ∘ invert p = maj := by
  funext ⟨x,y,z⟩
  cases p
  · simp [invert,X,Y,Z]
  simp only [Function.comp_apply,maj,apply3,invert,X,Y,Z,Bool.true_xor]
  change (!major (!x) (!y) (!z)) = major x y z
  cases x <;> cases y <;> simp [major]

def goal (p : Bool) := xor p ∘ disj ∘ invert p

theorem goal.swap (p i j k) : goal p (i,j,k) = goal p (j,i,k) := by
  simp only [goal,Function.comp_apply,disj,invert,X,Y,Z]
  rw [Bool.or_comm (xor p i)]

theorem goal.pivot (p k) : goal p (p,p,k) = k := by
  simp [goal,disj,invert,X,Y,Z]

theorem as_or (i j p u v : Bool) :
    xor (!p) (xor p (corner i j u v)) = (xor (!i) u || xor (!j) v) := by
  simp only [corner,Bool.not_xor,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,Bool.not_and]

end KnuthNet.Restriction.Edit
