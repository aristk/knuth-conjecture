import KnuthConjecture.Network.MarkedCut

set_option autoImplicit false

/-! # Joint deletion of an input and a fictitious private name -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

theorem Runs.free_cut (h : Runs D u n) (hb : Basic n) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hf : FreeAt D u n.v (n.X.erase i) i)
    (hn : ∀ s ∈ n.R, i ∈ s → q ∉ s) (ap : Apart [q,i] n.G)
    (diff : ∀ g ∈ n.G, g.a ≠ g.b) :
    ∃ m, Runs D u m ∧ m.X ⊆ (n.X.erase i).erase q ∧
      (∀ j ∈ m.X, ∀ x, D x → m.v x j = n.v x j) ∧ m.price + n.d q + 4 ≤ n.price := by
  by_cases hr : i ∈ n.R.flatten
  · exact h.free_row_cut hb ho hi hd hq ne fixed hf hr hn
  have no : i ≠ n.o := by
    intro e
    apply ho
    refine ⟨false,fun x hx => ?_⟩
    obtain ⟨y,hy,eq,_,bad⟩ := hf _ hx
    exact (bad (by rw [e];exact h.result.symm.agree hx hy eq)).elim
  have he : i ∈ refs n.G n.o := (mem_ports.mp ((List.mem_append.mp (hb.used _ hi)).resolve_left hr)).1
  obtain ⟨g,hg,gi⟩ := (of_ref he).resolve_left no
  obtain ⟨j,gj,nj⟩ := Box.reads.other gi (diff _ hg)
  obtain ⟨b,choose⟩ := h.select_gate hi hd hg gi gj nj
  let E x := D x ∧ n.v x g.dst = b
  have rep : Represents D E u n.v (n.X.erase i) := by
    intro x hx
    obtain ⟨y,hy,eq,ht,ne⟩ := hf x hx
    rcases choose _ _ hx hy ne (fun _ e hn => ht _ ((List.mem_erase_of_ne hn).mpr e)) with fx | fy
    · exact ⟨x,⟨hx,fx⟩,rfl,fun _ _ => rfl⟩
    exact ⟨_,⟨hy,fy⟩,eq,ht⟩
  have sub : ∀ x, E x → D x := fun _ hx => hx.1
  have hw (r) (e : r ∈ n.R) : 2 ≤ (omitNames [q,i] r).length := by
    have eq : omitNames [q,i] r = omitNames [q] r := by
      apply List.filter_congr
      intro t ht
      simp [show t ≠ i from fun e' => hr (List.mem_flatten.mpr ⟨r,e,e' ▸ ht⟩)]
    rw [eq]
    exact (single_width hb _ _ e).1
  obtain ⟨m,run,hx,hv,fee⟩ := (h.restrict sub).mark_external hb.live (rep.varies ho) hi hd hq ne
    (fixed.restrict sub) hg gi ⟨b,fun _ e => e.2⟩ ap hw
  have sub' : m.X ⊆ (n.X.erase i).erase q := by
    intro t ht
    obtain ⟨hm,ne⟩ := mem_omit.mp (hx ▸ ht)
    simp at ne
    exact (List.mem_erase_of_ne ne.1).mpr ((List.mem_erase_of_ne ne.2).mpr hm)
  have small : Represents D E u n.v m.X := by
    intro x hx
    obtain ⟨y,hy,eq,hw⟩ := rep _ hx
    exact ⟨y,hy,eq,fun _ e => hw _ (List.mem_of_mem_erase (sub' e))⟩
  obtain ⟨t,rt,tx,tv,tg⟩ := small.lift run rfl hv
  exact ⟨t,rt,tx.symm ▸ sub',tv,by rwa [Net.price,tx,tg,← Net.price]⟩

#print axioms Runs.free_cut

end KnuthNet
