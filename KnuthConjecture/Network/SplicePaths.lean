import KnuthConjecture.Network.FourChoices

set_option autoImplicit false

/-! # All occurrences of the projected primary before contraction -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

variable {D : Domain} {l' : Sig} {L : Row}

theorem InputTrace.lost_row (h : InputTrace D l' n m [q] f) (hr : Lin n.X n.Y n.R n.P)
    (hb : Basic n) (no : i ∉ m.R.flatten) (hl : L ∈ n.R) (hx : x ∈ L) (ex : f x = some i) :
    L.length = 3 ∧ q ∈ L := by
  obtain ⟨z,hz,he⟩ := h.reduction
  have hu := hr.rows _ (List.mem_flatten.mpr ⟨_,hl,hx⟩)
  have nx : x ∉ [q] := fun hm => by rw [(h.marks _ hu).mpr hm] at ex;contradiction
  have e := Option.some.inj ((he x hu nx).symm.trans ex)
  have ⟨h2,h3⟩ := single_width hb q _ hl
  apply h3
  apply Classical.byContradiction
  intro hn
  apply no
  have mem : omitNames [q] L ∈ n.R.map (omitNames [q]) := List.mem_map_of_mem hl
  have keep : omitNames [q] L ∈ (n.R.map (omitNames [q])).filter
      (fun r : Row => decide (3 ≤ r.length)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩
  exact List.mem_flatten.mpr ⟨_,hz.shape.mem_iff.mpr (List.mem_map_of_mem keep),
    List.mem_map.mpr ⟨x,mem_omit.mpr ⟨hx,nx⟩,e⟩⟩

theorem Box.reads.pair (h : g.reads q) (e : g.reads i) (ne : q ≠ i) (h' : g.reads j) : j = q ∨ j = i := by
  rcases Box.inputs h e ne with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp only [Box.reads,h1,h2] at h'
  · exact h'
  exact h'.symm

theorem Box.reads.preimage (h : A.image f = some B) (hr : B.reads x) :
    ∃ c, A.reads c ∧ f c = some x := by
  obtain ⟨ea,eb,_⟩ := Box.of_image h
  rcases hr with rfl | rfl
  · exact ⟨_,.inl rfl,ea⟩
  exact ⟨_,.inr rfl,eb⟩

theorem Box.reads.push (h : A.image f = some B) (hr : A.reads x) (ex : f x = some y) :
    B.reads y := by
  obtain ⟨ea,eb,_⟩ := Box.of_image h
  rcases hr with rfl | rfl
  · exact .inl (Option.some.inj (ex.symm.trans ea))
  exact .inr (Option.some.inj (ex.symm.trans eb))

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem ident : f i = some i := h.trace.identity _ (h.inputs ▸ h.triangle.left)

theorem sole : i ∉ m.R.flatten ∧ Sole m.G m.o i A :=
  Net.private_reader (h.inputs ▸ h.triangle.left)
    ((h.degree_eq i h.triangle.left).symm.trans h.triangle.first) (h.gates ▸ h.after) h.left

theorem out (hi : f l = some i) : l ≠ n.o := by
  intro e
  rw [e,h.trace.output] at hi
  exact h.sole.2.out (Option.some.inj hi.symm)

theorem row_start (hl : L ∈ n.R) (hi : i ∈ L) : ∃ c, L.Perm [q,c,i] := by
  obtain ⟨len,mem⟩ := h.trace.lost_row h.fit.run.lin h.basic h.sole.1 hl hi h.ident
  obtain ⟨l,he⟩ := three_perm len mem hi h.qi
  exact ⟨_,he.trans ((List.Perm.swap _ _ _).cons _)⟩

theorem reader (ht : B ∈ n.G) (hl : B.reads l) (he : f l = some i) :
    B = g ∨ (B = t ∧ l = x) ∨ GateFeed n f q i B.dst ∨ GateFeed n f g.dst i B.dst := by
  by_cases e : B = g
  · exact .inl e
  right
  have hd : f B.dst ≠ none := fun h' => e (h.internal ht h')
  have hit : B.receives f i := by rcases hl with rfl | rfl <;> simp [Box.receives,he]
  by_cases marked : ∃ a, B.reads a ∧ f a = none
  · obtain ⟨r,rr,er⟩ := marked
    have same : f B.dst = some i := by
      have hh := h.trace.action _ ht
      rcases Box.inputs hl rr (by intro eq;rw [eq,er] at he;contradiction) with ⟨el,eq⟩ | ⟨eq,el⟩ <;>
        simp only [Box.step,el,eq,er,he] at hh <;> exact hh.resolve_right hd
    have key := h.marks _ (h.fit.run.chain.cover _ (rr.refs ht _)) er
    simp at key
    right
    rcases key with rfl | rfl
    · exact .inl ⟨same,_,ht,rfl,rr,hit⟩
    exact .inr ⟨same,_,ht,rfl,rr,hit⟩
  have tag (a) (ha : B.reads a) : ∃ d, f a = some d := by
    cases ea : f a with
    | none => exact (marked ⟨_,ha,ea⟩).elim
    | some d => exact ⟨_,rfl⟩
  obtain ⟨a,ea⟩ := tag _ (.inl rfl)
  obtain ⟨b,eb⟩ := tag _ (.inr rfl)
  have mem : {B with a := a,b := b} ∈ m.G := by
    rw [h.trace.prog]
    exact List.mem_filterMap.mpr ⟨_,ht,by simp [Box.image,ea,eb]⟩
  have eq := h.sole.2.only _ mem (hit.imp (fun e => Option.some.inj (e.symm.trans ea))
    (fun e => Option.some.inj (e.symm.trans eb)))
  have eq' := h.fit.run.chain.same_box ht h.before
    ((congrArg Box.dst eq).trans (Box.of_image h.image).2.2.1.symm)
  subst B
  exact .inl ⟨rfl,(h.tx.pair h.ty h.xy hl).resolve_right (fun e => h.ij
    (Option.some.inj (he.symm.trans (e.symm ▸ h.yj))))⟩

theorem start_other (hs : StartFeed n f q i x) (he : GateFeed n f g.dst j y)
    (hx : f l = some i) (mem : l ∈ n.U ++ ids n.G) : l = i ∨ l = x := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ne
  rcases h.source mem hx ne with hh | hh
  · exact (h.unique_start h.triangle.left h.triangle.left hh hs).2
  exact (h.ij (h.unique_end hh he).1).elim

theorem end_other (hs : StartFeed n f q i x) (he : GateFeed n f g.dst j y)
    (hy : f l = some j) (mem : l ∈ n.U ++ ids n.G) : l = j ∨ l = y := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ne
  rcases h.source mem hy ne with hh | hh
  · exact (h.ij (h.unique_start h.triangle.left h.triangle.right hs hh).1).elim
  exact (h.unique_end hh he).2

end Splice
end KnuthNet
