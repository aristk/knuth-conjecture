import KnuthConjecture.Network.SplicePaths

set_option autoImplicit false

/-! # The two nontrivial transmissions have distinct controls -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}
/-- A binary operation on two primaries, possibly a ternary equation. -/
def Mixer (n : Net) (q i x : Nat) : Prop :=
  (∃ A ∈ n.G, A.dst = x ∧ A.reads q ∧ A.reads i) ∨ (∃ L ∈ n.R, L.Perm [q,x,i])

structure SplitFeed (σ τ : State145) (n m k : Net) (a : Nat → Nat) (q : Nat)
    (g : Box) (p : Nat) (b : Bool) (f : Wiring) (u i j : Nat) (t A : Box)
    (x y : Nat) (B : Box) : Prop extends Splice σ τ n m k a q g p b f u i j t A x y where
  start : StartFeed n f q i x
  feeder : B ∈ n.G
  dst : B.dst = y
  first : B.reads g.dst
  second : B.reads j

theorem Splice.split (h : Splice σ τ n m k a q g p b f u i j t A x y)
    (hs : StartFeed n f q i x) (he : GateFeed n f g.dst j y) :
    ∃ B, SplitFeed σ τ n m k a q g p b f u i j t A x y B := by
  obtain ⟨B,hb,ey,bg,l,bl,_,el⟩ := he.arg h.fix
  have or := h.end_other hs he el (h.fit.run.chain.cover _ (bl.refs hb _))
  have eq := or.resolve_right (fun e => h.fit.run.chain.no_self hb ((e.trans ey.symm) ▸ bl))
  exact ⟨_,h,hs,hb,ey,bg,eq ▸ bl⟩

namespace SplitFeed
variable (h : SplitFeed σ τ n m k a q g p b f u i j t A x y B)
include h

theorem finish : GateFeed n f g.dst j y := by
  refine ⟨h.yj,_,h.feeder,h.dst,h.first,?_⟩
  have e := h.swap.ident
  exact h.second.elim (fun a => .inl (a ▸ e)) (fun a => .inr (a ▸ e))

theorem mixer : Mixer n q i x := by
  rcases h.start with hs | hs
  · obtain ⟨l,hl,ex,lq,c,lc,_,ec⟩ := hs.arg h.mark
    have or := h.start_other h.start h.finish ec (h.fit.run.chain.cover _ (lc.refs hl _))
    have eq := or.resolve_right (fun e => h.fit.run.chain.no_self hl ((e.trans ex.symm) ▸ lc))
    exact .inl ⟨_,hl,ex,lq,eq ▸ lc⟩
  exact .inr hs

theorem gj : g.dst ≠ j := fun e => h.fit.run.chain.sep (List.mem_append_left _ h.swap.old_left)
  (mem_ids.mpr ⟨_,h.gate,e⟩)

theorem yj_ne : y ≠ j := fun e => h.fit.run.chain.sep (List.mem_append_left _ h.swap.old_left)
  (mem_ids.mpr ⟨_,h.feeder,h.dst.trans e⟩)

theorem no_j : ¬g.receives f j := by
  intro hit
  obtain ⟨l,hl,el⟩ : ∃ l, g.reads l ∧ f l = some j := by
    rcases hit with e | e
    · exact ⟨_,.inl rfl,e⟩
    exact ⟨_,.inr rfl,e⟩
  rcases h.end_other h.start h.finish el (h.fit.run.chain.cover _ (hl.refs h.gate _)) with e | e
  · exact h.opt.no_shared h.gate h.feeder (e ▸ hl) (Nat.le_of_eq h.single) h.first h.second
  exact h.fit.run.chain.no_cycle h.gate h.feeder h.first ((e.trans h.dst.symm) ▸ hl)

theorem distinct : x ≠ i := fun e => h.no_j (h.direct e)

theorem entry : i ∉ n.R.flatten ∨ (∃ R ∈ n.R, R.Perm [q,x,i]) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨R,hr,hi⟩ := List.mem_flatten.mp (Classical.byContradiction hn)
  obtain ⟨c,hc⟩ := h.row_start hr hi
  have hx := (h.unique_start h.triangle.left h.triangle.left (.inr ⟨_,hr,hc⟩) h.start).2
  exact ⟨_,hr,hx ▸ hc⟩

theorem absent : j ∉ n.R.flatten := by
  intro hj
  obtain ⟨R,hr,hi⟩ := List.mem_flatten.mp hj
  obtain ⟨c,hc⟩ := h.swap.row_start hr hi
  exact h.ij (h.unique_start h.triangle.left h.triangle.right h.start (.inr ⟨_,hr,hc⟩)).1

theorem last_reader (hc : C ∈ n.G) (cl : C.reads l) (el : f l = some j) :
    (C = t ∧ l = y) ∨ (C = B ∧ l = j) := by
  rcases h.swap.reader hc cl el with e | he | hs | he
  · have hh : g.reads l := e ▸ cl
    exact (h.no_j (hh.elim (fun a => .inl (a ▸ el)) (fun a => .inr (a ▸ el)))).elim
  · exact .inl he
  · exact (h.ij (h.unique_start h.triangle.left h.triangle.right h.start (.inl hs)).1).elim
  have eq := h.fit.run.chain.same_box hc h.feeder ((h.unique_end he h.finish).2.trans h.dst.symm)
  subst C
  have e := h.first.pair h.second h.gj cl
  exact .inr ⟨rfl,e.resolve_left (fun e => by rw [e,h.fix] at el;contradiction)⟩

theorem private_j : Sole n.G n.o j B :=
  ⟨h.swap.out h.swap.ident,fun _ hc hj => ((h.last_reader hc hj h.swap.ident).resolve_left
    (fun e => h.yj_ne e.2.symm)).1⟩

theorem private_y : Sole n.G n.o y t :=
  ⟨h.swap.out h.yj,fun _ hc hy => ((h.last_reader hc hy h.yj).resolve_right
    (fun e => h.yj_ne e.2)).1⟩

theorem private_g : Sole n.G n.o g.dst B := sole_of_count h.feeder h.first h.single

end SplitFeed
end KnuthNet
