import KnuthConjecture.Network.TrioFace

set_option autoImplicit false

/-! # Three gates for a function of odd weight on every face

The two branches of the last gate must each be a single gate on
primaries. A blocking value in either branch would force the other
one to avoid both operands, leaving it only one input. Both branches
are therefore affine even on the second restriction. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

abbrev Signal := Twin Trio
abbrev Cost := Marks Trio
def same (a : TB) : Signal := (a,a)
def basic : List Signal := [same X,same Y,same Z]

variable {E : Cost} {a b d t f : Signal} {L : List Signal} {x y z : TB} {n : Nat}

theorem basic_in (ha : a ∈ basic) : a.1 ∈ trio ∧ a.2 ∈ trio := by
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [same,trio]

theorem From.plain (h : From E basic t) :
    ∃ x ∈ trio, ∃ y ∈ trio, ∃ q : Bool → Bool → Bool, ∀ i, t.1 i = q (x i) (y i) := by
  obtain ⟨_,i,_,j,g⟩ := h
  exact ⟨_,(basic_in i).1,_,(basic_in j).1,g.base⟩

theorem From.not_full (h : From E basic t) : ¬Full t.1 := by
  obtain ⟨_,i,_,j,q,e⟩ := h.plain
  exact fun k => k.no_pair i j q e

private theorem collapse (h : From E basic t) (u : Bool → Bool)
    (e : ∀ i, f.1 i = u (t.1 i)) : ¬Full f.1 := by
  obtain ⟨_,i,_,j,q,d⟩ := h.plain
  exact fun k => k.no_pair i j (fun a b => u (q a b)) (fun _ => (e _).trans (congrArg u (d _)))

theorem From.not_full_two (h : From E basic t) (g : From E (t :: basic) f) : ¬Full f.1 := by
  intro k
  obtain ⟨x,xx,y,yy,op⟩ := g
  obtain ⟨q,e⟩ := op.base
  rcases List.mem_cons.mp xx with rfl|hx <;> rcases List.mem_cons.mp yy with rfl|hy
  · exact collapse h (fun i => q i i) e k
  · exact h.not_full (k.remove (basic_in hy).1 (fun i j => q j i) e)
  · exact h.not_full (k.remove (basic_in hx).1 q e)
  exact k.no_pair (basic_in hx).1 (basic_in hy).1 q e

theorem From.or_read (h : From E (t :: L) f) :
    From E L f ∨ ∃ b ∈ t :: L, Gate E t b f := by
  obtain ⟨x,xx,y,hy,op⟩ := h
  rcases List.mem_cons.mp xx with rfl|hx
  · exact .inr ⟨_,hy,op⟩
  rcases List.mem_cons.mp hy with rfl|hy
  · exact .inr ⟨_,List.mem_cons_of_mem _ hx,op.swap⟩
  exact .inl ⟨_,hx,_,hy,op⟩

private theorem escape {q : Bool → Bool → Bool} (k : Full f.1) (g : From E basic b)
    (e : ∀ i, f.1 i = q (a.1 i) (b.1 i)) (hx : x ∈ trio)
    (r : Bool → Bool) (eq : ∀ i, a.1 i = r (x i)) : False :=
  g.not_full (k.remove hx (fun i j => q (r i) j) (fun i => by rw [e,eq]))

private theorem remaining {i j : TB} (hx : x ∈ trio) (hy : y ∈ trio)
    (hi : i ∈ trio) (hj : j ∈ trio) (xy : x ≠ y)
    (ix : i ≠ x) (iy : i ≠ y) (jx : j ≠ x) (jy : j ≠ y) : i = j := by
  classical
  have pm := List.perm_cons_erase hx
  have rest (u : TB) (hu : u ∈ trio) (h : u ≠ x) := (List.mem_erase_of_ne h).mpr hu
  have pn := List.perm_cons_erase (rest _ hy (Ne.symm xy))
  have p := pm.trans (pn.cons _)
  have s := p.length_eq
  simp only [trio,List.length_cons,List.length_nil] at s
  obtain ⟨u,he⟩ := List.length_eq_one_iff.mp
    (by change 3 = (((trio.erase x).erase y).length + 1 + 1) at s;omega :
      ((trio.erase x).erase y).length = 1)
  have val (v : TB) (hv : v ∈ trio) (h₁ : v ≠ x) (h₂ : v ≠ y) : v = u := by
    have := (List.mem_erase_of_ne h₂).mpr (rest _ hv h₁)
    rw [he] at this
    exact List.mem_singleton.mp this
  exact (val _ hi ix iy).trans (val _ hj jx jy).symm

theorem branch_linear (h : From E basic a) (g : From E basic b) (k : Full f.1)
    (q : Bool → Bool → Bool) (e : ∀ i, f.1 i = q (a.1 i) (b.1 i)) : Linear a.2 := by
  obtain ⟨x,hx,y,hy,op⟩ := h
  have ax := (basic_in hx).1
  have ay := (basic_in hy).1
  obtain ⟨p,hp,alt⟩ := op.normal
  have xy : x.1 ≠ y.1 := by
    intro he
    exact escape k g e ay (fun i => p i i) (by intro i;rw [hp,he])
  rcases binary_shape p with ⟨r,rh⟩|⟨r,rh⟩|⟨s,sh⟩|⟨u,v,s,sh⟩
  · exact (escape k g e ax r (fun i => (hp i).trans (rh _ _))).elim
  · exact (escape k g e ay r (fun i => (hp i).trans (rh _ _))).elim
  · have both : BothArgs p := by
      exact ⟨⟨false,by rw [sh,sh];cases s <;> decide⟩,
        ⟨false,by rw [sh,sh];cases s <;> decide⟩⟩
    obtain ⟨u,v,_,_,t⟩ := alt both
    have ha := ((Linear.input (basic_in hx).2).map u).add ((Linear.input (basic_in hy).2).map v)
    rw [show a.2 = xor s ∘ pair xor (u ∘ x.2) (v ∘ y.2) from
      funext fun _ => (t _).trans (sh _ _)]
    exact ha.map _
  obtain ⟨i,hi,j,hj,t,ht⟩ := g.plain
  have avoid (w : TB) (hw : w ∈ trio) (d : Bool)
      (block : ∀ l, w l = d → a.1 l = s) : i ≠ w ∧ j ≠ w := by
    constructor
    · rintro rfl
      exact k.block hw hj d (fun m => q s (t d m)) (by
        intro l hl; rw [e,block l hl,ht,hl])
    rintro rfl
    exact k.block hw hi d (fun m => q s (t m d)) (by
      intro l hl; rw [e,block l hl,ht,hl])
  have aa := avoid _ ax u (by intro l hl;rw [hp,sh,hl];simp [corner])
  have ab := avoid _ ay v (by intro l hl;rw [hp,sh,hl];simp [corner])
  have ij := remaining ax ay hi hj xy aa.1 ab.1 aa.2 ab.2
  have fa : Full a.1 := k.remove hj (fun r l => q l (t r r)) (by intro l;rw [e,ht,ij])
  exact (fa.no_pair ax ay p hp).elim

theorem From.third (h : From E basic t) (g : From E (t :: basic) b)
    (w : From E (b :: t :: basic) f) (k : Full f.1) : Quadratic f.2 := by
  obtain ⟨x,xx,y,yy,op⟩ := w
  have two {x : Signal} (hx : x ∈ b :: t :: basic) : From E (t :: basic) x := by
    rcases List.mem_cons.mp hx with rfl|e
    · exact g
    exact .copy e
  have diff : x ≠ y := by
    intro e
    subst y
    obtain ⟨q,v⟩ := op.base
    obtain ⟨i,hi,j,hj,d⟩ := two xx
    obtain ⟨p,hp⟩ := d.base
    let z : Signal := (f.1, pair (fun x y => q (p x y) (p x y)) i.2 j.2)
    have d' : From E (t :: basic) z := by
      refine ⟨_,hi,_,hj,_,_,fun x y => q (p x y) (p x y),Tap.refl _,Tap.refl _,?_,rfl⟩
      funext a
      change f.1 a = _
      rw [v,hp];rfl
    exact h.not_full_two d' k
  have gate : Gate E t b f := by
    obtain ⟨q,e⟩ := op.base
    have left : x ∉ basic := fun hx =>
      h.not_full_two (two yy) (k.remove (basic_in hx).1 q e)
    have right : y ∉ basic := fun hy =>
      h.not_full_two (two xx) (k.remove (basic_in hy).1 (fun i j => q j i) e)
    simp only [List.mem_cons] at xx yy
    rcases xx with rfl|rfl|u <;> rcases yy with rfl|rfl|v <;> first
      | exact op
      | exact op.swap
      | contradiction
  obtain ⟨q,e⟩ := gate.base
  rcases g.or_read with flat|⟨a,m,gg⟩
  · have l := branch_linear h flat k q e
    have r := branch_linear flat h k (fun i j => q j i) e
    obtain ⟨v,ve⟩ := gate.alt
    rw [show f.2 = pair v t.2 b.2 from funext ve]
    exact l.binary r _
  obtain ⟨p,pe⟩ := gg.base
  rcases List.mem_cons.mp m with rfl|m
  · exact (collapse h (fun u => q u (p u u)) (by intro i;rw [e,pe]) k).elim
  have ft : Full t.1 := k.remove (basic_in m).1 (fun x y => q y (p y x))
    (by intro i;rw [e,pe])
  exact (h.not_full ft).elim

end KnuthNet.Restriction.Edit
