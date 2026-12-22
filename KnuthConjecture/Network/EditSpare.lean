import KnuthConjecture.Network.EditCost

set_option autoImplicit false

/-! # A tight restriction leaves no room for a constant input -/

namespace KnuthNet.Restriction.Edit

variable {α β : Type} {L R : List (Twin α)} {E : Marks α} {a b c d f : Twin α}
    {n k : Nat} {t : β → α}

def firstOn (t : β → α) (L : List (Twin α)) := L.map (fun x => x.1 ∘ t)

theorem mem_firstOn (t : β → α) (m : a ∈ L) : a.1 ∘ t ∈ firstOn t L := List.mem_map_of_mem m

theorem Build.code (h : Build E f L n) (t : β → α) : Code (f.1 ∘ t) (firstOn t L) n := by
  induction h with
  | stop h =>
    obtain ⟨_,m,u,v,e,_⟩ := h
    exact .stop (mem_firstOn t m) u (fun i => congrFun e (t i))
  | more h _ ih =>
    obtain ⟨_,ha,_,hb,g⟩ := h
    obtain ⟨q,op⟩ := g.base
    exact .more (mem_firstOn t ha) (mem_firstOn t hb) q (fun i => op (t i)) ih

theorem From.split (h : From E (c :: L) d) :
    From E L d ∨ (∃ b ∈ L, Gate E c b d) ∨ Gate E c c d := by
  obtain ⟨a,m,b,p,g⟩ := h
  rcases List.mem_cons.mp m with e|ma <;> rcases List.mem_cons.mp p with k|mb <;> subst_vars
  · exact .inr (.inr g)
  · exact .inr (.inl ⟨_,mb,g⟩)
  · exact .inr (.inl ⟨_,ma,g.swap⟩)
  exact .inl ⟨_,ma,_,mb,g⟩

theorem Build.agree {x y : α} (h : Build E f L n)
    (same : ∀ a ∈ L, a.1 x = a.1 y) : f.1 x = f.1 y := by
  induction h with
  | stop e =>
    obtain ⟨_,m,u,v,out,_⟩ := e
    simp [out,same _ m]
  | more step _ ih =>
    obtain ⟨_,ma,_,mb,g⟩ := step
    obtain ⟨q,e⟩ := g.base
    apply ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rw [e,e,same _ ma,same _ mb]
    exact same _ hz

theorem Build.forget (h : Build E f (c :: L) n)
    (bound : Needs (f.1 ∘ t) (firstOn t L) n) (chg : Changes (f.1 ∘ t))
    (fixed : ∃ p, ∀ i, c.1 (t i) = p) : Build E f L n := by
  obtain ⟨p,hp⟩ := fixed
  induction n generalizing L with
  | zero =>
    cases h with
    | stop e =>
      obtain ⟨x,m,j⟩ := e
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨i,k,ne⟩ := chg
        obtain ⟨u,v,e,_⟩ := j
        simp [e,hp] at ne
      exact .stop ⟨_,m,j⟩
  | succ n ih =>
    cases h with
    | @more _ d _ step tail =>
      rcases step.split with s|⟨b,hb,g⟩|g
      · apply Build.more s
        obtain ⟨a,m,b,l,hg⟩ := s
        obtain ⟨q,e⟩ := hg.base
        exact ih (tail.mono (fun _ x => x) (List.Perm.swap _ _ _).subset)
          (bound.spend (mem_firstOn t m) (mem_firstOn t l) q (fun i => e (t i)))
      · obtain ⟨q,e⟩ := g.base
        have cost := bound.copy (d := c.1 ∘ t) (mem_firstOn t hb) (fun _ => p) hp
        have full := cost.copy (d := d.1 ∘ t) (List.mem_cons_of_mem _ (mem_firstOn t hb))
          (q p) (by intro i;simp [e,hp])
        exact (Nat.not_succ_le_self n (full (tail.code t))).elim
      obtain ⟨q,e⟩ := g.base
      obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ (show L ≠ [] by
        intro nil
        subst L
        obtain ⟨i,k,ne⟩ := chg
        apply ne
        apply tail.agree (x := t i) (y := t k)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> simp [e,hp])
      have cost := bound.copy (d := c.1 ∘ t) (mem_firstOn t ma) (fun _ => p) hp
      have full := cost.copy (d := d.1 ∘ t) List.mem_cons_self (fun x => q x x)
        (fun i => e (t i))
      exact (Nat.not_succ_le_self n (full (tail.code t))).elim

end KnuthNet.Restriction.Edit
