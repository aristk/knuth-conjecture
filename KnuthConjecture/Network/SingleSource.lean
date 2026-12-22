import KnuthConjecture.Network.SingleMark

set_option autoImplicit false

/-! # Possible sources of a primary after a single transmission -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def ArmSource (n : Net) (q i e : Nat) : Prop :=
  e = i ∨ (∃ r ∈ n.R, r.Perm [q,e,i]) ∨ ∃ g ∈ n.G, g.dst = e ∧ g.reads q ∧ g.reads i

theorem ArmSource.contact (h : ArmSource n q i e) (ne : e ≠ i) : Contact n q i := by
  rcases h.resolve_left ne with ⟨_,hr,perm⟩ | ⟨_,hg,_,hq,hi⟩
  · exact .inl ⟨_,hr,perm.length_eq,perm.mem_iff.mpr (by simp),perm.mem_iff.mpr (by simp)⟩
  exact .inr ⟨_,hg,hq,hi⟩

namespace SingleMark
variable (h : SingleMark D s n m q f)
include h

theorem simple (hi : i ∈ m.X) (hg : g ∈ n.G) (gq : g.reads q) (ge : g.reads e)
    (ei : f e = some i) : e = i := by
  apply Classical.byContradiction
  intro ne
  rcases List.mem_append.mp (h.before.chain.cover _ (ge.refs hg _)) with hu | ho
  · obtain ⟨r,hr,perm⟩ := h.pair hi hu ei ne
    exact (Net.private_reader h.input h.once hg gq).1 (List.mem_flatten.mpr
      ⟨_,hr,perm.mem_iff.mpr List.mem_cons_self⟩)
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp ho
  have aq := h.gate ha (by rw [ei];exact fun e => ne (Option.some.inj e.symm))
  exact h.before.chain.no_loop hg ((Net.private_reader h.input h.once hg gq).2.only _ ha aq ▸ ge)

theorem source (hi : i ∈ m.X) (he : e ∈ n.U ++ ids n.G) (ei : f e = some i) :
    ArmSource n q i e := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ne
  rcases List.mem_append.mp he with hu | ho
  · exact .inl (h.pair hi hu ei ne)
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp ho
  have aq := h.gate ha (by rw [ei];exact fun e => ne (Option.some.inj e.symm))
  have hh := h.action _ ha
  have hit : A.receives f i := by
    unfold Box.step at hh
    split at hh
    · exact (ne (Option.some.inj (hh.symm.trans ei))).elim
    · left
      exact Eq.trans (by assumption) ((hh.resolve_right (by simp [ei])).symm.trans ei)
    · right
      exact Eq.trans (by assumption) ((hh.resolve_right (by simp [ei])).symm.trans ei)
    · simp [ei] at hh
  obtain ⟨l,hl,lf⟩ := hit.name
  exact .inr ⟨_,ha,rfl,aq,h.simple hi ha aq hl lf ▸ hl⟩

theorem at_least_one (hi : i ∈ m.X) (hj : j ∈ m.X) (ne : i ≠ j)
    (he : ArmSource n q i e) (hc : ArmSource n q j c) : e = i ∨ c = j := by
  obtain ⟨ix,ni⟩ := h.marked_off hi
  obtain ⟨jx,nj⟩ := h.marked_off hj
  have nd : [q,i,j].Nodup := by simp at ni nj;simp [ne,Ne.symm ni,Ne.symm nj]
  exact Classical.or_iff_not_imp_left.mpr fun ei =>
    Classical.byContradiction fun cj =>
      (he.contact ei).single h.before h.input ix jx nd h.once (hc.contact cj)

end SingleMark

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem different : ∀ g ∈ m.G, g.a ≠ g.b := by
  intro g hg eq
  cases ea : f g.a with
  | none =>
    have hh := h.trace.action _ hg
    simp [Box.step,← eq,ea] at hh
    exact h.mark.kept hg hh
  | some a' =>
    have mem : {g with a := a', b := a'} ∈ k.G := by
      rw [h.trace.prog]
      exact List.mem_filterMap.mpr ⟨_,hg,by simp [Box.image,← eq,ea]⟩
    have ne := h.optimal.different (nonconstant h.clean (by have := h.lower;omega))
    rw [h.merged.gates] at ne
    exact ne _ (List.mem_map_of_mem mem) rfl

end TrioProjection
end KnuthNet
