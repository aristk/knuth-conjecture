import KnuthConjecture.Network.InnerPlan

set_option autoImplicit false

/-! # Private arguments of the first AND compare primary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {U Z W : List Nat} {v : Row} {L H : Rows} {o : Nat}

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h


theorem outer_leaf (hs : s.Perm [j,x,y]) (hx : x ∉ I.flatten) : False := by
  have hr := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm
  obtain ⟨U,Z,hm,hi⟩ := h.rows.iso.minor hr.lin.square h.rows.aux
  obtain ⟨l1,l2,nd⟩ := h.tight_sizes hm hi
  have ha : Atoms σ n.v (places n.X I) := by
    intro w hw
    obtain ⟨m,e⟩ := places.mem.mp hw
    obtain ⟨v,hv,wv⟩ := List.mem_flatten.mp m
    have hu := h.ordinary h.external (h.rows.row hv) wv e
    exact atom_iff.mpr (.inr ⟨_,h.primary hu,(h.reads _ hu).2⟩)
  obtain ⟨z,hz,hb⟩ := reaches (t := t) (fun e =>
    h.opt.aux_varies h.varies h.basic h.rows.aux (h.cut.value.fixed e)) b
  obtain ⟨τ,e,sub,pl,hf,point⟩ := plan_singles h.grant.inst ha z hz
  simp only [ite_eq_left nd,Int.zero_add] at pl
  have fix : Fixed τ.Dom (n.port i) :=
    ((h.opt.run.lin.isolate h.opt.run.holds h.rows.aux h.rows.perm h.rows.iso).restrict sub.dom).fixed
      (Fixed.parity hf)
  have lt : τ.Fp.length < σ.Fp.length := sub.dim.resolve_left (by
    intro eq
    exact h.opt.aux_varies h.varies h.basic h.rows.aux (eq ▸ fix))
  by_cases ez : e = 0
  · subst e
    obtain ⟨ρ,T,W,S,B,sub',hs',mv,fee⟩ := h.deleted hm hi hs hx pl (.inl hf)
    have ht := h.grant.sub hs'
    have hc (w) (hw : ρ.Dom w) : (cut11 σ t p b).Dom w := by
      refine (cut_dom11 h.grant.inst h.cut.linear h.cut.pivot h.cut.odd b w).mpr ⟨hs'.dom _ hw,?_⟩
      exact (h.cut.value.symm.agree (hs'.dom _ hw) hz (fix.eq (sub'.dom _ hw) (point rfl))).trans hb
    have hp : 10 < phi11 ρ := by
      have := mv.rank_price ht.inst (fun i e => (ht.inputs i e).affine h.linear)
        (h.enough hs' (fun _ hw => (hf _ hw).restrict sub'.dom))
      have := h.opt.run.ports_price h.basic
      have := h.bad
      have := phi_le ht.inst
      have := phi_even11 ρ
      unfold bill at fee
      omega
    obtain ⟨_,run,inputs,value,le⟩ := h.cut.first.block_move ht.run h.basic
      (varies_large ht.inst hp) h.ends.one h.ends.two h.ends.ne
      (fix.restrict sub'.dom) (h.cut.blocked.restrict hc) mv
    have := h.limit (ht.keep run (fun _ e => mv.inputs _ (inputs ▸ e))
      (by intro u _;rw [Net.port,value];rfl)) hp (Nat.lt_of_le_of_lt (sub_rank sub') lt)
    omega
  have no : q ∉ (I ++ J).flatten := fun e => h.external (h.rows.perm.flatten.mem_iff.mpr e)
  have keep (v) (_ : v ∈ I.flatten) (_ : v ≠ i) : ((I ++ J).flatten ++ n.P).count v = n.d v :=
    (h.rows.perm.flatten.append_right _).count_eq _ |>.symm
  obtain ⟨_,_,_,_,_,sub',step⟩ := h.apply_plan hr.lin hr.holds no h.rows.iso hm hi pl (.inl hf)
    (h.room hm hi keep)
  exact h.no_step ((step.perm h.rows.perm.symm).mono (by simp only [ite_true]; omega))
    (Nat.lt_of_le_of_lt (sub_rank sub') lt)

theorem inside_both (hs : s.Perm [j,x,y]) : x ∈ I.flatten ∧ y ∈ I.flatten :=
  ⟨Classical.byContradiction (h.outer_leaf hs),
    Classical.byContradiction (h.outer_leaf (hs.trans ((List.Perm.swap _ _ _).cons j)))⟩

theorem impossible : False := by
  obtain ⟨_,_,_,_,_,f⟩ := h.swap.private_face
  rcases f.three_cases h.partner_short with ⟨x,hx,y,hy,hs⟩ | ⟨x,hx,y,hy,hs⟩
  · exact (h.exterior_of_pair hx hy hs).elim (h.outer_leaf hs)
      (h.outer_leaf (hs.trans ((List.Perm.swap _ _ _).cons j)))
  have hi : s ⊆ n.Y := by
    intro w hw
    have := hs.mem_iff.mp hw
    simp at this
    rcases this with rfl | rfl | rfl
    · exact h.ends.right.aux
    · exact hx
    exact hy
  have h' := InnerFace.mk f h.partner_short hi
  have lt := h.smaller h' hs (h.inside_both hs).1 (h.inside_both hs).2
  rcases h.three_cases h.len with ⟨w,hw,_,_,hp⟩ | ⟨w,_,v,_,hp⟩
  · exact h.opt.run.lin.out (h.inner (hp.mem_iff.mpr (by simp))) hw
  exact Nat.lt_asymm lt (h'.smaller h hp (h'.inside_both hp).1 (h'.inside_both hp).2)

#print axioms impossible
end InnerFace

theorem PaidDuo.pair (h : PaidDuo σ n a q l g i j r s K) : Comparison n i r := by
  obtain ⟨_,_,_,_,_,f⟩ := h.private_face
  exact (f.shape h.short).resolve_right (fun e => e.impossible)

#print axioms PaidDuo.pair
end KnuthNet
