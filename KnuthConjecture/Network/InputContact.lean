import KnuthConjecture.Network.InputTrace
import KnuthConjecture.Network.SignalPaths

set_option autoImplicit false

/-! # When can a fixed input create a new primary argument of an AND? -/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {v : Values} {X Y M : List Nat} {R : Rows}
  {n m : Net} {f : Wiring} {q i j : Nat} {g : Box}

/-- Two names share an ordinary gate or a ternary equation. -/
def Contact (n : Net) (q i : Nat) : Prop :=
  (∃ r ∈ n.R, r.length = 3 ∧ q ∈ r ∧ i ∈ r) ∨ ∃ g ∈ n.G, g.reads q ∧ g.reads i

theorem single_width (h : Basic n) (q) (r) (hr : r ∈ n.R) :
    2 ≤ (omitNames [q] r).length ∧
    ((omitNames [q] r).length = 2 → r.length = 3 ∧ q ∈ r) := by
  have hh := length_omit [q] r (by simp)
  have := h.normal.wide r hr
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    (h.normal.distinct _ hr).count] at hh
  split at hh <;> first | exact ⟨by omega,fun _ => ⟨by omega,by assumption⟩⟩ | omega

theorem double_width (h : Basic n) (hne : q ≠ i) (hn : ¬Contact n q i)
    (r) (hr : r ∈ n.R) : 2 ≤ (omitNames [q,i] r).length := by
  have hh := length_omit [q,i] r (by simp [hne])
  have := h.normal.wide r hr
  have no (he : r.length = 3) (hq : q ∈ r) (hi : i ∈ r) := hn (.inl ⟨_,hr,he,hq,hi⟩)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    (h.normal.distinct _ hr).count] at hh
  by_cases hq : q ∈ r <;> by_cases hi : i ∈ r <;> simp [hq,hi] at hh <;> try omega
  by_cases eq : r.length = 3
  · exact (no eq hq hi).elim
  omega

theorem Contact.apart (hn : ¬Contact n q i)
    (hd : ∀ g ∈ n.G, g.a ≠ g.b) : Apart [q,i] n.G := by
  intro g hg ha hb
  simp at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hd g hg (ha.trans hb.symm)
  · exact hn (.inr ⟨_,hg,.inl ha.symm,.inr hb.symm⟩)
  · exact hn (.inr ⟨_,hg,.inr hb.symm,.inl ha.symm⟩)
  exact hd g hg (ha.trans hb.symm)

theorem InputTrace.no_fix (h : InputTrace D s n m M f) (hr : Chain n.U n.G n.o)
    (ha : Apart M n.G) (hb : bonus f n.G n.o = 0)
    (hu : i ∈ n.U) (hg : g ∈ n.G) (hi : g.reads i) (hm : i ∈ M) : ¬Fixed D (n.port g.dst) := by
  have hn := hr.no_internal h.action ha (fun _ hu => (h.marks _ hu).mp) hb
  intro he
  have ht : f i = none := (h.marks i hu).mpr hm
  have hh : f g.a = none ∨ f g.b = none := by
    rcases hi with rfl | rfl
    · exact .inl ht
    exact .inr ht
  exact hn _ (mem_ids.mpr ⟨_,hg,rfl⟩) (h.force g hg hh he)

theorem Chain.keep_primary {G : Program} {U : List Nat} {o : Nat} (h : Chain U G o)
    (ha : Action f G) (hi : i ∈ U) (hf : ∀ t ∈ U, f t = some i → t = i)
    (hm : ∀ t ∈ U ++ ids G, f t = none → t = q)
    (hn : ∀ g ∈ G, g.reads q → ¬g.reads i) :
    ∀ t ∈ U ++ ids G, f t = some i → t = i := by
  induction G generalizing U with
  | nil => simpa [ids] using hf
  | cons g G ih =>
    have sub (j) (hj : j ∈ (g.dst :: U) ++ ids G) : j ∈ U ++ ids (g :: G) := by
      simpa [ids,or_assoc,or_left_comm,or_comm] using hj
    have nd : f g.dst ≠ some i := by
      intro e
      have hh := ha.head
      have hd : g.dst ≠ i := fun e => h.2.2.1 (e.symm ▸ hi)
      cases ex : f g.a <;> cases ey : f g.b <;>
        simp only [Box.step,ex,ey,e,Option.some.injEq,reduceCtorEq,or_false] at hh
      · exact hn _ List.mem_cons_self (.inl (hm _ (List.mem_append_left _ h.1) ex).symm)
          (.inr (hf _ h.2.1 (ey.trans (congrArg some hh.symm))).symm)
      · exact hn _ List.mem_cons_self (.inr (hm _ (List.mem_append_left _ h.2.1) ey).symm)
          (.inl (hf _ h.1 (ex.trans (congrArg some hh.symm))).symm)
      exact hd hh.symm
    have hh := ih h.2.2.2 ha.tail (List.mem_cons_of_mem _ hi)
      (fun t ht e => hf _ ((List.mem_cons.mp ht).resolve_left (fun eq => nd (eq ▸ e))) e)
      (fun _ ht => hm _ (sub _ ht)) (fun _ hg => hn _ (List.mem_cons_of_mem _ hg))
    intro t ht
    exact hh t (by simpa [ids,or_assoc,or_left_comm,or_comm] using ht)

theorem InputTrace.and_origin (h : InputTrace D s n m [q] f) (hr : Chain n.U n.G n.o)
    (ht' : Basic n) (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hi : i ∈ m.X) (hg : g ∈ m.G) (ha : g.conj = true) (hu : g.reads i) :
    Contact n q i ∨ ∃ b ∈ n.G, b.conj = true ∧ b.reads i := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  have hx := hi
  rw [h.inputs] at hx
  have hx' := (mem_omit.mp hx).1
  have ap : Apart [q] n.G := by
    intro b he h1 h2
    exact hd b he ((List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm)
  have no := hr.no_internal h.action ap (fun _ hu => (h.marks _ hu).mp) hb
  have hf : ∀ t ∈ n.U, f t = some i → t = i := by
    intro t ht he
    rcases h.origin _ hi _ ht he with e | ⟨r,hr,h2,hi⟩
    · exact e
    obtain ⟨h3,hq⟩ := (single_width ht' q r hr).2 h2
    exact (hn (.inl ⟨_,hr,h3,hq,hi⟩)).elim
  have hh (t) (ht : t ∈ n.U ++ ids n.G) (he : f t = none) : t = q := by
    rcases List.mem_append.mp ht with hr | hr
    · exact List.mem_singleton.mp ((h.marks _ hr).mp he)
    exact (no t hr he).elim
  have keep := hr.keep_primary h.action (List.mem_append_left n.Y hx') hf hh
    (fun b h r s => hn (.inr ⟨_,h,r,s⟩))
  rw [h.prog] at hg
  obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp hg
  obtain ⟨ea,eb,_,ec⟩ := Box.of_image he
  obtain ⟨hm,hm'⟩ := box_refs hb n.o
  refine ⟨_,hb,ec.trans ha,?_⟩
  rcases hu with hu | hu
  · exact .inl (keep _ (hr.cover _ hm) (hu.symm ▸ ea)).symm
  exact .inr (keep _ (hr.cover _ hm') (hu.symm ▸ eb)).symm

#print axioms InputTrace.and_origin

end KnuthNet
