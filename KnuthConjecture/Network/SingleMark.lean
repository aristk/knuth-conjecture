import KnuthConjecture.Network.TrioCommon

set_option autoImplicit false

/-! # A restriction at a single position -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure SingleMark (D : Domain) (s : Sig) (n m : Net) (q : Nat) (f : Wiring) : Prop
    extends InputTrace D s n m [q] f where
  before : Runs D s n
  live : Live n.G n.o
  input : q ∈ n.X
  once : n.d q = 1
  zero : bonus f n.G n.o = 0

theorem TrioProjection.mark (h : TrioProjection σ τ ρ n a q i j u r t b m k l f) :
    SingleMark ρ.Dom (target ρ) m k u f :=
  ⟨h.trace,h.restrict h.res,h.res.live,h.res.inputs.symm ▸ h.third,h.once,h.zero⟩

namespace SingleMark
variable (h : SingleMark D s n m q f)
include h

theorem ref_count (hg : g ∈ n.G) (gq : g.reads q) : (refs n.G n.o).count q = 1 := by
  have hd := h.once
  rw [n.degree (List.mem_append_left _ h.input)] at hd
  have := List.count_pos_iff.mpr (gq.refs hg n.o)
  omega

theorem apart : Apart [q] n.G := by
  intro g hg ga gb
  have gq : g.reads q := .inl (List.mem_singleton.mp ga).symm
  have hd := h.ref_count hg gq
  rw [(refs_perm (List.perm_cons_erase hg) n.o).count_eq] at hd
  exact (gq.distinct hd).1 ((List.mem_singleton.mp ga).trans (List.mem_singleton.mp gb).symm)

theorem marked : f q = none := (h.marks _ (List.mem_append_left _ h.input)).mpr (by simp)

theorem kept (hg : g ∈ n.G) : f g.dst ≠ none :=
  h.before.chain.no_internal h.action h.apart (fun _ e => (h.marks _ e).mp) h.zero _
    (mem_ids.mpr ⟨_,hg,rfl⟩)

theorem mark_only (he : e ∈ n.U ++ ids n.G) (hh : f e = none) : e = q := by
  rcases List.mem_append.mp he with hu | hd
  · exact List.mem_singleton.mp ((h.marks _ hu).mp hh)
  obtain ⟨g,hg,rfl⟩ := mem_ids.mp hd
  exact (h.kept hg hh).elim

theorem gate (hg : g ∈ n.G) (ne : f g.dst ≠ some g.dst) : g.reads q := by
  have eq := h.action _ hg
  have he : f g.a = none ∨ f g.b = none := by
    cases ea : f g.a <;> cases eb : f g.b <;> simp [Box.step,ea,eb] at eq ⊢
    exact ne eq
  exact he.imp (fun e => (h.mark_only (h.before.chain.cover _ (box_refs hg n.o).1) e).symm)
    (fun e => (h.mark_only (h.before.chain.cover _ (box_refs hg n.o).2) e).symm)

theorem one_row (hr : r ∈ n.R) (qr : q ∈ r) (hs : r₂ ∈ n.R) (qs : q ∈ r₂) : r = r₂ := by
  apply Classical.byContradiction
  intro ne
  have hd := h.once
  have pe := (List.perm_cons_erase hr).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hs)).cons _)
  rw [n.degree (List.mem_append_left _ h.input),pe.flatten.count_eq] at hd
  simp only [List.flatten_cons,List.count_append] at hd
  have := List.count_pos_iff.mpr qr
  have := List.count_pos_iff.mpr qs
  omega

theorem width (hr : r ∈ n.R) (hh : (omitNames [q] r).length = 2) : r.length = 3 ∧ q ∈ r := by
  have hd := h.once
  rw [n.degree (List.mem_append_left _ h.input),(List.perm_cons_erase hr).flatten.count_eq,
    List.flatten_cons,List.count_append] at hd
  have eq := length_omit [q] r (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eq
  have := h.before.wide _ hr
  exact ⟨by omega,List.count_pos_iff.mp (by omega)⟩

theorem pair (hi : i ∈ m.X) (he : e ∈ n.U) (ei : f e = some i) (ne : e ≠ i) :
    ∃ r ∈ n.R, r.Perm [q,e,i] := by
  obtain ⟨r,hr,hw,ir⟩ := (h.origin i hi e he ei).resolve_left ne
  obtain ⟨len,qr⟩ := h.width hr hw
  obtain ⟨v,red,act⟩ := h.reduction
  have eq : e ≠ q := by intro eq;rw [eq,h.marked] at ei;contradiction
  have ni : i ≠ q := by simpa using (h.marked_off hi).2
  rw [act e he (by simp [eq])] at ei
  have er : e ∈ r := by
    apply Classical.byContradiction
    intro no
    apply ne
    rw [← Option.some.inj ei]
    refine red.closed (fun p => e = p) ?_ e rfl
    intro w hw ht l hl el j _
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    exact (no ((h.one_row hr qr hs (h.width hs ht).2).symm ▸ (el.symm ▸ (mem_omit.mp hl).1 : e ∈ s))).elim
  have nd : [q,e,i].Nodup := by simp [ne,eq.symm,ni.symm]
  exact ⟨_,hr,(perm_of_nodup_subset145 _ r nd (by simp [qr,er,ir]) (by simp [len])).symm⟩

end SingleMark
end KnuthNet
