import KnuthConjecture.Network.SkipPrivate

set_option autoImplicit false

/-! # The blocking and passing phases of a first AND operand -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J : Rows} {r : Row}

structure AndFace (σ : State145) (n : Net) (g : Box) (i : Nat) (t : Sig)
    (p : Nat) (b : Bool) : Prop where
  inst11 : Inst11 σ
  first : FirstAnd n g
  reads : g.reads i
  linear : BoolLinearForm t
  value : Same σ.Dom (n.port i) t
  pivot : p ∈ σ.Fp
  odd : t (σ.dir p) = true
  blocked : Fixed (cut11 σ t p b).Dom (n.port g.dst)

theorem FirstAnd.face (hg : FirstAnd n g) (gi : g.reads i)
    (run : Runs σ.Dom (target σ) n) (hi : Inst11 σ)
    (hl : BoolLinearForm t) (hs : Same σ.Dom (n.port i) t)
    (hv : ¬Fixed σ.Dom (n.port i)) : ∃ p b, AndFace σ n g i t p b := by
  obtain ⟨p,hp,ho⟩ := affine_pivot hl (fun e => hv (hs.fixed e))
  obtain ⟨b,hb⟩ := run.blocking_cut hi hl hs hp ho hg.gate hg.conj gi
  exact ⟨_,_,hi,hg,gi,hl,hs,hp,ho,hb⟩

theorem Extra.face (h : Extra σ n a q l) (hg : FirstAnd n g) (hr : g.reads i) :
    ∃ t p b, AndFace σ n g i t p b := by
  obtain ⟨t,hl,hs⟩ := h.grant.affine _ (hg.mem hr)
  refine ⟨_,hg.face hr h.opt.run h.grant.inst hl hs ?_⟩
  rcases List.mem_append.mp (hg.mem hr) with hx | hy
  · exact h.opt.nonconstant h.varies _ hx
  exact h.opt.aux_varies h.varies h.basic hy

namespace AndFace

variable (h : AndFace σ n g i t p b)
include h

theorem sub (d) : Sub σ (cut11 σ t p d) := X11.netCutSub h.inst11 h.linear h.pivot h.odd d

theorem rank (d) : (cut11 σ t p d).Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot d

theorem fixed (d) : Fixed (cut11 σ t p d).Dom (n.port i) :=
  (h.value.restrict (h.sub d).dom).fixed
    ⟨d,fun x hx => ((cut_dom11 h.inst11 h.linear h.pivot h.odd d x).mp hx).2⟩

theorem cheap (d) (hd : 6 < cost11 σ t p d) : cost11 σ t p (!d) ≤ 4 := by
  have := cost_avg11 h.inst11 t h.pivot d
  have := cost_even11 σ t p d
  omega

theorem price (ex : Extra σ n a q l) (hs : SupportRows n i I J)
    (hr : r ∈ I) (hc : cost11 σ t p d ≤ 8) :
    saving n i r < cost11 σ t p d := by
  have hp := ex.big
  have hd := h.rank d
  unfold cost11 at hc ⊢
  have ht := ex.grant.sub (h.sub d)
  obtain ⟨m,_,hm,fee⟩ := ht.run.pivot ex.basic (varies_large ht.inst (by omega))
    hs.aux (h.fixed d) hs.perm hs.iso hr
  have := ex.limit (ht.rebuilt hm) (by omega) (by omega)
  unfold bill at this
  unfold saving
  omega

theorem six (ex : Extra σ n a q l) (hs : SupportRows n i I J)
    (hr : r ∈ I) (hc : 4 ≤ saving n i r) (d) : cost11 σ t p d = 6 := by
  have high (u) : cost11 σ t p u ≤ 6 := by
    apply Int.le_of_not_gt
    intro hn
    have := h.cheap _ hn
    have := h.price ex hs hr (d := !u) (by omega)
    omega
  have h1 := high d
  have := h.price ex hs hr (d := d) (by omega)
  have := cost_even11 σ t p d
  omega

theorem different (ex : Extra σ n a q l) (d) :
    Fixed (cut11 σ t p d).Dom (n.port g.a) ↔ ¬Fixed (cut11 σ t p d).Dom (n.port g.b) := by
  have vary (u) (hu : u ∈ n.U) : ¬Fixed σ.Dom (n.port u) := by
    rcases List.mem_append.mp hu with hx | hy
    · exact ex.opt.nonconstant ex.varies _ hx
    exact ex.opt.aux_varies ex.varies ex.basic hy
  have ne (fa : Fixed (cut11 σ t p d).Dom (n.port g.a))
      (fb : Fixed (cut11 σ t p d).Dom (n.port g.b)) : False := by
    have h1 := (ex.grant.affine _ h.first.left).on_half h.linear h.inst11 h.pivot h.odd fa
    have h2 := (ex.grant.affine _ h.first.right).on_half h.linear h.inst11 h.pivot h.odd fb
    exact ex.opt.operands ex.varies _ h.first.gate ((h1.resolve_left (vary _ h.first.left)).trans
      (h2.resolve_left (vary _ h.first.right)).symm)
  refine ⟨ne,fun e => ?_⟩
  rcases h.reads with eq | eq
  · exact eq ▸ h.fixed d
  exact (e (eq ▸ h.fixed d)).elim

theorem block_price (ex : Extra σ n a q l) (hs : SupportRows n i I J)
    (hr : r ∈ I) (hc : cost11 σ t p b ≤ 8) :
    (saving n i r : Int) + 1 < cost11 σ t p b := by
  have hp := ex.big
  have hd := h.rank b
  unfold cost11 at hc ⊢
  have ht := ex.grant.sub (h.sub b)
  obtain ⟨m,f,hm,fee⟩ := ht.run.pivot ex.basic (varies_large ht.inst (by omega))
    hs.aux (h.fixed b) hs.perm hs.iso hr
  have := ex.limit (ht.rebuilt hm) (by omega) (by omega)
  unfold bill at this
  have := hm.block h.first.gate (h.first.port (.inl rfl)) (h.first.port (.inr rfl))
    h.blocked (h.different ex b)
  unfold saving
  omega

#print axioms six
#print axioms block_price

end AndFace
end KnuthNet
