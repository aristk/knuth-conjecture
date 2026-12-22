import KnuthConjecture.Network.PrefixCost

set_option autoImplicit false

/-! # Gate count for a list of available signals -/

namespace KnuthNet.Restriction.Edit

variable {α β : Type} {L R : List (Bit α)} {a b d f : Bit α} {n k : Nat}

/-- A straight-line calculation with unary output phase. -/
inductive Code (f : Bit α) : List (Bit α) → Nat → Prop
  | stop {L : List (Bit α)} {a : Bit α} (ha : a ∈ L) (u : Bool → Bool) (out : ∀ t, f t = u (a t)) : Code f L 0
  | more {L : List (Bit α)} {a b d : Bit α} {n : Nat} (ha : a ∈ L) (hb : b ∈ L) (q : Bool → Bool → Bool)
      (op : ∀ t, d t = q (a t) (b t)) (tail : Code f (d :: L) n) : Code f L (n+1)

def Needs (f : Bit α) (L : List (Bit α)) (n : Nat) : Prop :=
  ∀ ⦃k⦄, Code f L k → n ≤ k

theorem needs_of_lower (enc : α → KnuthMatrix.Bits) (dec : KnuthMatrix.Bits → α)
    (inv : ∀ t, dec (enc t) = t) (low : Lower f L n) : Needs f L n := by
  intro k run
  induction run generalizing n with
  | stop ha u out =>
    exact Nat.le_of_not_gt fun lt => finish enc dec inv (low.weaken lt) ha u out
  | more ha hb q op _ ih =>
    cases n
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih (advance low ha hb q op))

theorem Needs.spend (h : Needs f L (n+1)) (ha : a ∈ L) (hb : b ∈ L)
    (q : Bool → Bool → Bool) (eq : ∀ t, d t = q (a t) (b t)) :
    Needs f (d :: L) n := fun _ c => Nat.le_of_succ_le_succ (h (.more ha hb q eq c))

theorem Code.replace (c : Code f L k)
    (sub : ∀ x ∈ L, ∃ y ∈ R, ∃ u : Bool → Bool, ∀ i, x i = u (y i)) :
    Code f R k := by
  induction c generalizing R with
  | stop ha u out =>
    obtain ⟨y,m,v,e⟩ := sub _ ha
    exact .stop m (u ∘ v) (fun i => (out i).trans (congrArg u (e i)))
  | @more L a b d n ha hb q op _ ih =>
    obtain ⟨x,hx,u,e⟩ := sub _ ha
    obtain ⟨y,hy,v,g⟩ := sub _ hb
    refine .more (d := d) hx hy (fun i j => q (u i) (v j))
      (by intro i;rw [op,e,g]) (ih ?_)
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,List.mem_cons_self,id,fun _ => rfl⟩
    obtain ⟨w,hw,u,h⟩ := sub _ ht
    exact ⟨_,List.mem_cons_of_mem _ hw,u,h⟩

theorem Needs.sub (h : Needs f L n) (sub : R ⊆ L) : Needs f R n :=
  fun _ c => h (c.replace fun _ m => ⟨_,sub m,id,fun _ => rfl⟩)

theorem Needs.copy (h : Needs f L n) (ha : a ∈ L) (u : Bool → Bool)
    (eq : ∀ t, d t = u (a t)) : Needs f (d :: L) n := by
  intro k c
  apply h
  apply c.replace
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨_,ha,u,eq⟩
  exact ⟨_,hz,id,fun _ => rfl⟩

theorem Code.final (h : Code f L k) (ha : a ∈ L) (q : Bool → Bool → Bool)
    (eq : ∀ x, d x = q (f x) (a x)) : Code d L (k+1) := by
  induction h with
  | stop hb u out =>
    exact .more (d := d) hb ha (fun i j => q (u i) j) (by intro x;rw [eq,out])
      (.stop List.mem_cons_self id (fun _ => rfl))
  | more hx hy u op _ ih =>
    exact .more hx hy u op (ih (List.mem_cons_of_mem _ ha))

theorem Needs.undo (h : Needs f L (n+1)) (ha : a ∈ L) (q : Bool → Bool → Bool)
    (eq : ∀ x, f x = q (d x) (a x)) : Needs d L n :=
  fun _ c => Nat.le_of_succ_le_succ (h (c.final ha q eq))

end KnuthNet.Restriction.Edit
