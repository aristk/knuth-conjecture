import KnuthConjecture.Network.MatchedTriangle

set_option autoImplicit false

/-! # Disjoint matched triples in the exact residual network -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {u v' i' j' r' : Nat}

theorem _root_.KnuthChart.Direct.overlap (h : Direct τ u i j) (ht : Inst37 τ)
    (hr : Relates τ [v',i',j']) (hq : q ∈ [u,i,j]) (he : q ∈ [v',i',j']) :
    [v',i',j'].Perm [u,i,j] := by
  obtain ⟨a,b,perm⟩ : ∃ a b, [v',i',j'].Perm [q,a,b] := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨_,_,.refl _⟩
    · exact ⟨_,_,.swap _ _ _⟩
    exact ⟨v',i',((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)⟩
  obtain ⟨ha,hb,_⟩ := h.group ht hq (hr.perm perm)
  apply perm.trans
  refine perm_of_nodup_subset145 _ _ (perm.nodup_iff.mp hr.nd) ?_ (by simp)
  intro k hk
  simp at hk
  rcases hk with rfl | rfl | rfl <;> assumption

structure Matched (σ τ : State145) (t : Sig) (i : Nat) (B : List Nat) : Prop where
  rel : Relates τ B
  phase : ∀ z, Changes σ τ t z → z i = parityOver B z

theorem Matched.perm {B C : List Nat} (h : Matched σ τ t i B) (hp : B.Perm C) :
    Matched σ τ t i C :=
  ⟨h.rel.perm hp,fun _ hz => (h.phase _ hz).trans (par_perm hp _)⟩

variable {F : Int} {W : List Nat} {s : Sig} {c : Int} {w : Bits}

namespace Multi
variable (h : Multi σ τ t F W)
include h

theorem disjoint (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j)
    (ha : Matched σ τ t i [u,p,r']) (hb : Matched σ τ t j [v',i',j'])
    (hd : Direct τ u p r') (hu : q ∈ [u,p,r']) (hv : q ∈ [v',i',j']) : False := by
  have hm := hb.perm (hd.overlap h.clean hb.rel hu hv)
  obtain ⟨z,hz,ho⟩ := h.distinct.2 i hi j hj ne
  exact ho ((ha.phase z hz).trans (hm.phase z hz).symm)

theorem large : 16 ≤ phi11 τ := by
  apply Int.le_of_not_gt
  intro small
  have := phi_even11 τ
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil W (by
    intro e
    have := h.many
    simp [e] at this)
  obtain ⟨j,hj,ne,_⟩ := third_of_large h.fixed.nd h.many i i
  obtain ⟨u,p,r,ha,ea⟩ := h.toExact.match_at hi
  obtain ⟨v',i',j',hb,eb⟩ := h.toExact.match_at hj
  have sm := (h.residual.small (by omega)).2.1
  have hd : τ.Re.length = τ.Fp.length + 1 := by
    rcases sm with ⟨_,f,g⟩ | ⟨_,f,g⟩
    · exact (ha.not_isolated (isolated_of_free (independent_free h.clean (by omega))
        (ha.real _ List.mem_cons_self))).elim
    omega
  have nd : ([u,p,r] ++ [v',i',j']).Nodup := List.nodup_append.mpr
    ⟨ha.nd,hb.nd,fun x ex y ey e =>
      h.disjoint hi hj ne.symm ⟨ha,ea⟩ ⟨hb,eb⟩ (ha.direct_one h.clean hd) ex (e ▸ ey)⟩
  have := nodup_length_le145 _ τ.Re nd (fun _ e => (List.mem_append.mp e).elim
    (ha.real _) (hb.real _))
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  omega

theorem mounted (he : Equality τ k a) (hi : i ∈ W) :
    ∃ u x y, Mounted τ k a u x y ∧ Matched σ τ t i [u,a x,a y] := by
  obtain ⟨v',j',p',hr,hf⟩ := h.toExact.match_at hi
  obtain ⟨u,x,y,hm,hv⟩ := h.below.ports _ h.clean h.rank k a he _ (hr.real _ List.mem_cons_self)
    hr.not_isolated
  exact ⟨u,x,y,hm,Matched.perm ⟨hr,hf⟩ (hm.direct.overlap h.clean hr hv List.mem_cons_self)⟩

#print axioms large
#print axioms mounted

end Multi

end KnuthNet
