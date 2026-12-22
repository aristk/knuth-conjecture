import KnuthConjecture.Network.EditRun

set_option autoImplicit false

/-! # Normalize phases on the first restriction

A gate which still depends on both inputs has two invertible unary
maps at its input ports. Absorb those maps into its operation. The
second restriction applies the same operation with a possible change
at each marked source. -/

namespace KnuthNet.Restriction.Edit

variable {α β : Type} {x y z : Bit α} {E : Marks α} {a b d f : Twin α}
    {L : List (Twin α)} {p q : Bool → Bool → Bool} {u v : Bool → Bool}

def BothArgs (q : Bool → Bool → Bool) : Prop :=
  (∃ j, q false j ≠ q true j) ∧ (∃ i, q i false ≠ q i true)

def Result (E : Marks α) (a b f : Twin α) (q : Bool → Bool → Bool) : Prop :=
  ∃ u v, May E a.1 u ∧ May E b.1 v ∧
    ∀ x, f.2 x = q (u (a.2 x)) (v (b.2 x))

theorem unary (u : Bool → Bool) (x : Bool) :
    u x = xor (u false) (x && xor (u false) (u true)) := by
  cases x <;> simp only [Bool.true_and,Bool.false_and,Bool.xor_false,
    ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem phase {u : Bool → Bool} (h : u false ≠ u true) :
    ∀ x, u x = xor (u false) x := by
  intro x
  cases x
  · exact (Bool.xor_false _).symm
  rw [Bool.xor_true]
  exact Bool.eq_not_of_ne (Ne.symm h)

theorem transmits {u : Bool → Bool} {a b : Bool} (h : u a ≠ u b) : u false ≠ u true := by
  intro eq
  apply h
  rw [unary u a,unary u b,eq]
  simp

private theorem restore (h : u false ≠ u true) (m : u = v ∨ Paid E x) :
    ∃ w, May E x w ∧ ∀ i, v i = u (w i) := by
  rcases m with rfl|m
  · exact ⟨id,.inl rfl,fun _ => rfl⟩
  refine ⟨fun i => xor (u false) (v i),.inr m,fun i => ?_⟩
  rw [phase h (xor _ _),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem Gate.normal (g : Gate E a b f) :
    ∃ q, (∀ x, f.1 x = q (a.1 x) (b.1 x)) ∧ (BothArgs q → Result E a b f q) := by
  obtain ⟨_,_,p,⟨u,v,ex,ey,c⟩,⟨r,s,hx,hy,k⟩,lo,hi⟩ := g
  rw [ex,hx] at lo
  rw [ey,hy] at hi
  refine ⟨fun i j => p (u i) (r j),fun t => congrFun lo t,?_⟩
  rintro ⟨⟨j,hj⟩,⟨i,hi'⟩⟩
  have ux : u false ≠ u true := fun e => hj (congrArg (fun t => p t (r j)) e)
  have rx : r false ≠ r true := fun e => hi' (congrArg (p (u i)) e)
  obtain ⟨w,hw,ew⟩ := restore ux c
  obtain ⟨z,hz,ez⟩ := restore rx k
  refine ⟨w,z,hw,hz,fun t => ?_⟩
  simp only [hi,pair,Function.comp_apply,ew,ez]

theorem Gate.base (g : Gate E a b f) : ∃ q : Bool → Bool → Bool, ∀ x, f.1 x = q (a.1 x) (b.1 x) := by
  obtain ⟨q,h,_⟩ := g.normal
  exact ⟨q,h⟩

theorem Gate.alt (g : Gate E a b f) : ∃ q : Bool → Bool → Bool, ∀ x, f.2 x = q (a.2 x) (b.2 x) := by
  obtain ⟨_,_,p,⟨_,v,_,ey,_⟩,⟨_,s,_,hy,_⟩,_,hi⟩ := g
  rw [ey,hy] at hi
  exact ⟨fun i j => p (v i) (s j),fun t => congrFun hi t⟩

def Root (E : Marks α) (a b f : Twin α) : Prop := ∃ d, Gate E a b d ∧ Tap E d f

theorem Root.swap (h : Root E a b f) : Root E b a f := by
  obtain ⟨_,g,t⟩ := h
  exact ⟨_,g.swap,t⟩

theorem Root.normal (h : Root E a b f) (varies : Changes f.1) :
    ∃ q, (∀ x, f.1 x = q (a.1 x) (b.1 x)) ∧
      (BothArgs q → ∃ u v w, May E a.1 u ∧ May E b.1 v ∧ May E f.1 w ∧
        ∀ x, f.2 x = w (q (u (a.2 x)) (v (b.2 x)))) := by
  obtain ⟨d,g,r,s,l,m,k⟩ := h
  obtain ⟨p,hp,e⟩ := g.normal
  obtain ⟨i,j,ne⟩ := varies
  rw [l] at ne
  have hr := transmits (u := r) ne
  have cuts : EqualCuts d.1 f.1 := by
    intro i j
    rw [l]
    simp only [Function.comp_apply]
    rw [phase hr (d.1 i),phase hr (d.1 j)]
    exact ⟨congrArg (xor _),fun h => by simpa using congrArg (xor (r false)) h⟩
  refine ⟨fun x y => r (p x y),fun x => (congrFun l x).trans (congrArg r (hp _)),?_⟩
  rintro ⟨⟨j,hj⟩,⟨i,hi⟩⟩
  obtain ⟨u,v,hu,hv,op⟩ := e ⟨⟨j,fun h => hj (congrArg r h)⟩,⟨i,fun h => hi (congrArg r h)⟩⟩
  rcases k with rfl|k
  · exact ⟨u,v,id,hu,hv,.inl rfl,fun x => (congrFun m x).trans (congrArg _ (op x))⟩
  refine ⟨u,v,fun x => s (xor (r false) x),hu,hv,.inr (k.move cuts),fun x => ?_⟩
  simp only [m,Function.comp_apply,op]
  rw [phase hr (p _ _),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem Build.last (h : Build E f L 1) :
    ∃ a ∈ L, ∃ b ∈ L, Root E a b f := by
  cases h with
  | more g h =>
    cases h with
    | stop e =>
      obtain ⟨d,m,t⟩ := e
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨a,u,b,v,w⟩ := g
        exact ⟨_,u,_,v,_,w,t⟩
      exact ⟨_,m,_,m,d,⟨_,_,fun x _ => x,Tap.refl _,Tap.refl _,rfl,rfl⟩,t⟩

end KnuthNet.Restriction.Edit
