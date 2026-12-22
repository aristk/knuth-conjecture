import KnuthConjecture.Network.Edit

set_option autoImplicit false

/-! # Removing the readers of one input

An occurrence of the control becomes a unary change. Keeping the
source of each such change in the list of marks also covers
successive changes and changes shared between different readers. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix TableSearch

variable {α β : Type} {L R : List (Twin α)} {E F : Marks α} {a b d : Twin α}
    {U : List Nat} {G : Program} {o i : Nat} {V : Nat → Twin α}

theorem End.mono (h : End E L d) (le : E ⊆ F) (sub : L ⊆ R) : End F R d := by
  obtain ⟨_,m,t⟩ := h
  exact ⟨_,sub m,t.mono le⟩

private theorem update (h : End E L b) {u v : Bool → Bool}
    (eq : d.1 = u ∘ b.1 ∧ d.2 = v ∘ b.2) :
    ∃ x, End (x :: E) L d := by
  obtain ⟨a,m,t⟩ := h
  have hh : d = (u ∘ b.1,v ∘ b.2) := Prod.ext eq.1 eq.2
  exact ⟨a.1,a,m,hh.symm ▸ t.mark u v⟩

private def Reads (i : Nat) (E : Marks α) (L : List (Twin α))
    (V : Nat → Twin α) (U : List Nat) : Prop :=
  ∀ j ∈ U, j ≠ i → End E L (V j)

private def Steps (V : Nat → Twin α) (G : Program) : Prop :=
  ∀ g ∈ G, g.a ≠ g.b ∧
    ∃ q, (V g.dst).1 = pair q (V g.a).1 (V g.b).1 ∧ (V g.dst).2 = pair q (V g.a).2 (V g.b).2

private theorem run (hc : Chain U G o) (step : Steps V G) (inp : Reads i E L V U)
    (hi : i ∈ U) (ctrl : ∃ u v, (V i).1 = (fun _ => u) ∧ (V i).2 = (fun _ => v))
    (ho : o ≠ i) :
    ∃ F n, E ⊆ F ∧ F.length ≤ E.length + (refs G o).count i ∧
      n + (refs G o).count i = G.length ∧ Build F (V o) L n := by
  induction G generalizing U L E with
  | nil =>
    exact ⟨E,0,fun _ e => e,by simp [refs,ho],by simp [refs,ho],.stop (inp _ hc ho)⟩
  | cons g G ih =>
    obtain ⟨ne,q,a,b⟩ := step g List.mem_cons_self
    have tail {E : Marks α} {L : List (Twin α)} := ih (E := E) (L := L) hc.2.2.2 (fun t ht => step t (List.mem_cons_of_mem _ ht))
    have index : i ∈ g.dst :: U := List.mem_cons_of_mem _ hi
    by_cases read : g.a = i ∨ g.b = i
    · obtain ⟨u,v,hu,hv⟩ := ctrl
      obtain ⟨x,hx⟩ : ∃ x, End (x :: E) L (V g.dst) := by
        rcases read with rfl|rfl
        · rw [hu] at a
          rw [hv] at b
          exact update (u := q u) (v := q v) (inp _ hc.2.1 ne.symm) ⟨a,b⟩
        rw [hu] at a
        rw [hv] at b
        exact update (u := fun x => q x u) (v := fun x => q x v) (inp _ hc.1 ne) ⟨a,b⟩
      have sub : E ⊆ x :: E := fun _ h => List.mem_cons_of_mem _ h
      obtain ⟨F,n,le,ln,cnt,res⟩ := tail (E := x :: E) (L := L) (by
        intro j hj nj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hx
        exact (inp _ hj nj).mono sub (fun _ e => e)) index
      have eq : (refs (g :: G) o).count i = (refs G o).count i + 1 := by
        rcases read with rfl|rfl <;> simp [refs,ne,Ne.symm ne]
      rw [eq,List.length_cons]
      rw [List.length_cons] at ln
      exact ⟨F,n,sub.trans le,by omega,by omega,res⟩
    obtain ⟨ha,hb⟩ := not_or.mp read
    have add : From E L (V g.dst) := by
      obtain ⟨_,x,hx⟩ := inp _ hc.1 ha
      obtain ⟨_,y,hy⟩ := inp _ hc.2.1 hb
      exact ⟨_,x,_,y,_,_,q,hx,hy,a,b⟩
    have sub : L ⊆ V g.dst :: L := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨F,n,le,ln,cnt,res⟩ := tail (E := E) (L := (V g.dst) :: L) (by
      intro j hj nj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨_, List.mem_cons_self, Tap.refl _⟩
      exact (inp _ hj nj).mono (fun _ e => e) sub) index
    have eq : (refs (g :: G) o).count i = (refs G o).count i := by
      simp [refs,ha,hb]
    rw [eq,List.length_cons]
    exact ⟨F,n+1,le,ln,by omega,.more (add.mono le (fun _ e => e)) res⟩

theorem Build.map {n : Nat} (h : Build E d L n) (u : Bool → Bool) :
    Build E (u ∘ d.1,u ∘ d.2) L n := by
  induction h with
  | stop h =>
    obtain ⟨a,m,t⟩ := h
    exact .stop ⟨_,m,t.map u⟩
  | more h _ ih => exact .more h ih

def slices (x y : α → β) (f : Bit β) : Twin α := (f ∘ x,f ∘ y)

theorem extract {D : Domain} {s : Sig} {v : Values} {f : Bit β} {T : List (Bit β)}
    (m : Model D s v U f T) (h : Active D s U G v o) (hi : i ∈ U)
    (x y : α → β) (ctrl : ∃ u w, ∀ t, m.label i (x t) = u ∧ m.label i (y t) = w)
    (varies : Changes (f ∘ x)) (le : ∀ j ∈ U, j ≠ i → slices x y (m.label j) ∈ L) :
    ∃ E n, E.length ≤ (refs G o).count i ∧ n + (refs G o).count i = G.length ∧
      Build E (slices x y f) L n := by
  let V := fun j => slices x y (fun t => v (m.row t) j)
  have st : Steps V G := by
    intro g hg
    obtain ⟨q,hq⟩ := Box.table (h.sound g hg)
    obtain ⟨p,hp⟩ := hq.phase
    exact ⟨h.different g hg,fun a b => xor p (q a b),funext (fun _ => hp _ (m.valid _)),
      funext (fun _ => hp _ (m.valid _))⟩
  have inp : Reads i [] L V U := by
    intro j hj ne
    obtain ⟨p,hp⟩ := m.read j hj
    exact ⟨_,le j hj ne,xor p,xor p,funext (fun _ => hp _),funext (fun _ => hp _),.inl rfl⟩
  obtain ⟨u,w,eq⟩ := ctrl
  obtain ⟨p,hp⟩ := m.read i hi
  have a : (V i).1 = fun _ => xor p u :=
    funext fun _ => (hp _).trans (congrArg (xor p) (eq _).1)
  have b : (V i).2 = fun _ => xor p w :=
    funext fun _ => (hp _).trans (congrArg (xor p) (eq _).2)
  obtain ⟨q,hq⟩ := h.result.phase
  obtain ⟨r,hr⟩ := m.out
  have val (t) : f t = xor (xor r q) (v (m.row t) o) := by
    have e := hq _ (m.valid t)
    rw [hr] at e
    unfold wire at e
    rw [Bool.xor_assoc,← e,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have ho : o ≠ i := by
    rintro rfl
    obtain ⟨j,k,ne⟩ := varies
    exact ne ((val _).trans ((congrArg (xor (xor r q))
      ((congrFun a j).trans (congrFun a k).symm)).trans (val _).symm))
  obtain ⟨E,n,_,len,cnt,g⟩ := run h.chain st inp hi ⟨_,_,a,b⟩ ho
  have ans : slices x y f = (xor (xor r q) ∘ (V o).1,xor (xor r q) ∘ (V o).2) :=
    Prod.ext (funext fun _ => val _) (funext fun _ => val _)
  rw [ans]
  exact ⟨E,n,by simpa using len,cnt,g.map _⟩

end KnuthNet.Restriction.Edit
