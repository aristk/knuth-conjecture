import KnuthConjecture.Network.PrimaryRoot

set_option autoImplicit false

/-! # Where the last two branches can meet

The root must use the last gate. If it also reads one of that
gate's arguments we could merge both operations on the first
restriction. Apart from parallel branches this leaves a chain
from the first gate, with a second use of its output at the root. -/

namespace KnuthNet.Restriction.Edit

variable {E : Cost} {a b d t f u : Signal} {L : List Signal}

def Parallel (E : Cost) : Prop :=
  ∃ t b d, From E basic t ∧ From E (t :: basic) b ∧ From E (t :: basic) d ∧
    Root E b d threshold

def Nested (E : Cost) : Prop :=
  ∃ t a c b d, From E basic t ∧ a ∈ basic ∧ c ∈ basic ∧ Gate E t a b ∧ Gate E b c d ∧
    Root E t d threshold

theorem cannot (low : Lower f.1 (L.map Prod.fst) 2)
    (ma : a ∈ L) (mb : b ∈ L) (q : Bool → Bool → Bool)
    (eq : ∀ i, f.1 i = q (a.1 i) (b.1 i)) : False :=
  finish3 (advance low (List.mem_map_of_mem ma) (List.mem_map_of_mem mb) q eq)
    (a := f.1) List.mem_cons_self id (fun _ => rfl)

theorem Root.base (h : Root E a b f) :
    ∃ q : Bool → Bool → Bool, ∀ i, f.1 i = q (a.1 i) (b.1 i) := by
  obtain ⟨_,g,r,_,e,_,_⟩ := h
  obtain ⟨q,hq⟩ := g.base
  exact ⟨fun x y => r (q x y),fun i => (congrFun e i).trans (congrArg r (hq i))⟩

private theorem adjacent (low : Lower f.1 (L.map Prod.fst) 2)
    (ma : a ∈ L) (mb : b ∈ L) (g : Gate E a b d) (r : Root E a d f) : False := by
  obtain ⟨u,eu⟩ := g.base
  obtain ⟨q,eq⟩ := r.base
  exact cannot low ma mb (fun x y => q x (u x y)) (by intro i;rw [eq,eu])

private theorem around_first (first : From E basic t) (next : From E (t :: basic) b)
    (last : From E (b :: t :: basic) d) (root : Root E t d threshold) :
    Parallel E ∨ Nested E := by
  have low := next.use (first.use basic_cost)
  have short (g : From E (t :: basic) d) : False :=
    root.no_short (L := d :: t :: basic) (g.use (first.use basic_cost)) (by simp) (by simp)
  have mt : t ∈ b :: t :: basic := List.mem_cons_of_mem _ List.mem_cons_self
  have mb : b ∈ b :: t :: basic := List.mem_cons_self
  rcases last.or_read with g|⟨c,m,h⟩
  · exact (short g).elim
  obtain ⟨q,eq⟩ := root.base
  obtain ⟨r,er⟩ := h.base
  rcases List.mem_cons.mp m with rfl|m1
  · exact (cannot low mt mb (fun x y => q x (r y y)) (by intro i;rw [eq,er])).elim
  rcases List.mem_cons.mp m1 with rfl|m2
  · exact (adjacent low mt mb h.swap root).elim
  rcases next.or_read with g|⟨a,m',h'⟩
  · exact .inl ⟨_,_,_,g,first.mono (fun _ e => e) (List.subset_cons_of_subset _
      (fun _ e => e)),⟨b,List.mem_cons_self,c,List.mem_cons_of_mem _ m2,h⟩,root⟩
  rcases List.mem_cons.mp m' with rfl|m'
  · obtain ⟨p,hp⟩ := h'.base
    exact (cannot low mt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
      (fun x y => q x (r (p x x) y)) (by intro i;rw [eq,er,hp])).elim
  exact .inr ⟨_,_,_,_,_,first,m',m2,h',h,root⟩

theorem Build.branches (h : Build E threshold basic 4) : Parallel E ∨ Nested E := by
  cases h
  rename_i t first h
  cases h
  rename_i b next h
  cases h
  rename_i d last h
  obtain ⟨x,xx,y,yy,root⟩ := h.last
  have low := next.use (first.use basic_cost)
  have step (u) (mu : u ∈ b :: t :: basic) (r : Root E u d threshold) :
      Parallel E ∨ Nested E := by
    rcases List.mem_cons.mp mu with rfl|mu
    · rcases last.or_read with g|⟨y,hy,op⟩
      · exact .inl ⟨_,_,_,first,next,g,r⟩
      exact (adjacent low List.mem_cons_self hy op r).elim
    rcases List.mem_cons.mp mu with rfl|mu
    · exact around_first first next last r
    exact (exclude_primary first next last mu List.mem_cons_self r).elim
  rcases List.mem_cons.mp xx with rfl|mx <;> rcases List.mem_cons.mp yy with rfl|my
  · obtain ⟨q,e⟩ := root.base
    exact (finish3 (last_cost first next last) (a := y.1) List.mem_cons_self
      (fun j => q j j) e).elim
  · exact step _ my root.swap
  · exact step _ mx root
  exact (root.no_short low mx my).elim

end KnuthNet.Restriction.Edit
