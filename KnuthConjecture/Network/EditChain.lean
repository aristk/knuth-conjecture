import KnuthConjecture.Network.EditSlope

set_option autoImplicit false

/-! # An independent summand follows a private XOR chain -/

namespace KnuthNet.Restriction.Edit

variable {β : Type} {L : List (Twin (Bool × β))} {E : Marks (Bool × β)}
    {a b c d f : Twin (Bool × β)} {n : Nat} {s : Bit (Bool × β)}

theorem reset_changes (bound : Needs f.1 (c.1 :: firstOn id L) (n+1)) (ff : Flips f.1)
    (hc : Flips c.1) [Nonempty β] : Changes (f.1 ∘ reset c.1) := by
  obtain ⟨i⟩ := ‹Nonempty β›
  apply Classical.byContradiction
  intro no
  have cheap : Code f.1 (c.1 :: firstOn id L) 0 := by
    refine .stop List.mem_cons_self (fun b => xor b (f.1 (reset c.1 i))) ?_
    intro x
    have eq : f.1 (reset c.1 i) = f.1 (reset c.1 x.2) :=
      Classical.byContradiction (fun h => no ⟨_,_,h⟩)
    rw [eq,ff.eval x,hc.eval x,ff.eval (reset c.1 x.2)]
    simp [reset]
  exact Nat.not_succ_le_zero _ (bound cheap)

theorem undo_flip (ff : Flips f.1) (fb : Flat b) (mb : b ∈ L)
    (op : ∀ x, d.1 x = xor (s x) (c.1 x)) (u : Bool → Bool) (eq : ∀ x, s x = u (b.1 x))
    (low : Needs (f.1 ∘ reset c.1) (firstOn (reset c.1) L) n) :
    Needs (f.1 ∘ reset d.1) (firstOn (reset c.1) L) (n-1) := by
  cases n
  · exact fun _ _ => Nat.zero_le _
  apply low.undo (mem_firstOn _ mb) (fun x y => xor (u y) x)
  intro x
  simp only [Function.comp_apply,fb.reset]
  rw [ff.eval (reset c.1 x),ff.eval (reset d.1 x)]
  simp [reset,op,eq]

/-- At each step c is the only signal that carries the independent bit.
    Fix it to zero. A first read becomes unary, and the residual price
    rules out every further read of the old signal. -/
theorem Build.slope [Nonempty β] (h : Build E f (c :: L) n)
    (ff : Flips f.1) (hc : Flips c.1) (sc : Slope c.2)
    (flat : ∀ a ∈ L, Flat a) (bound : Needs f.1 (c.1 :: firstOn id L) n)
    (low : Needs (f.1 ∘ reset c.1) (firstOn (reset c.1) L) (n-1)) : Slope f.2 := by
  induction n generalizing c L with
  | zero =>
    cases h with
    | stop e =>
      obtain ⟨a,m,u,v,h1,h2,_⟩ := e
      rw [h2]
      apply Slope.map
      rcases List.mem_cons.mp m with e|m
      · exact e.symm ▸ sc
      exact ⟨false,fun x => by simp [(flat _ m x).2]⟩
  | succ n ih =>
    cases h with
    | @more _ d _ step tail =>
      have diff (u : Bool → Bool) (e : ∀ x, d.1 x = u (c.1 x)) : False :=
        Nat.not_succ_le_self n ((bound.copy List.mem_cons_self u e) (tail.code id))
      rcases step.split with data|⟨b,mb,g⟩|g
      · have rest : Build E f (c :: d :: L) n :=
          tail.mono (fun _ x => x) (List.Perm.swap _ _ _).subset
        have fd := data.flat flat
        obtain ⟨x,m,y,p,gate⟩ := data
        obtain ⟨q,op⟩ := gate.base
        apply ih rest hc sc (by
          intro a ma
          rcases List.mem_cons.mp ma with rfl|ma
          · exact fd
          exact flat _ ma)
        · apply (bound.spend (d := d.1) (List.mem_cons_of_mem _ (mem_firstOn id m))
            (List.mem_cons_of_mem _ (mem_firstOn id p)) q op).sub
          exact (List.Perm.swap _ _ _).subset
        cases n
        · exact fun _ _ => Nat.zero_le _
        exact low.spend (mem_firstOn _ m) (mem_firstOn _ p) q (fun i => op (reset c.1 i))
      · obtain ⟨q,e⟩ := g.base
        have next : Build E f (d :: L) n := by
          apply (tail.mono (fun _ x => x) (List.Perm.swap _ _ _).subset).forget
            (t := reset c.1) _ (reset_changes bound ff hc) ⟨false,hc.reset⟩
          apply low.copy (mem_firstOn _ mb) (q false)
          intro x
          simp [e,hc.reset]
        have hd : Flips d.1 := by
          intro x he
          apply ff x
          apply next.agree
          intro t mt
          rcases List.mem_cons.mp mt with rfl|mt
          · exact he
          exact (flat _ mt x).1
        obtain ⟨sd,u,op⟩ := g.slope (flat _ mb) hd sc diff
        apply ih next hd sd flat
        · apply (bound.spend (d := d.1) List.mem_cons_self
            (List.mem_cons_of_mem _ (mem_firstOn id mb)) q e).sub
          exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (fun _ x => x))
        rw [firstOn_reset flat d.1 c.1]
        exact undo_flip ff (flat _ mb) mb (s := u ∘ b.1) op u (fun _ => rfl) low
      obtain ⟨q,e⟩ := g.base
      exact (diff (fun x => q x x) e).elim

#print axioms Build.slope

end KnuthNet.Restriction.Edit
