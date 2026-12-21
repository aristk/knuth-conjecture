import KnuthConjecture.Network.LiftBudget

set_option autoImplicit false

/-! # Every gate pruned before the lifted AND sees one old primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem lost (ha : A ∈ L) : A.reads i ∨ A.reads j := by
  have he := h.lost_le (K := L.erase A) List.erase_subset
  have hp := List.perm_cons_erase ha
  have hv := (hp.map (fun b => [b.a,b.b])).flatten
  have hw : (arguments L).Perm ([A.a,A.b] ++ arguments (L.erase A)) := hv
  have hh := h.budget.2.2.2.1
  rw [hw.count_eq,hw.count_eq,hp.length_eq,List.length_cons,List.count_append,List.count_append] at hh
  apply Classical.byContradiction
  intro hn
  obtain ⟨hi,hj⟩ := not_or.mp hn
  have ni : i ∉ [A.a,A.b] := by simpa [Box.reads] using hi
  have nj : j ∉ [A.a,A.b] := by simpa [Box.reads] using hj
  rw [List.count_eq_zero.mpr ni,List.count_eq_zero.mpr nj] at hh
  omega

theorem passes (ha : A ∈ L) : f A.dst ≠ none := by
  rcases h.lost ha with hi | hj
  · rw [h.send ha hi];simp
  rw [h.swap.send ha hj];simp

theorem routed_gate : f g.dst = some g.dst := by
  have hs := h.action _ h.gate
  rcases Box.inputs h.ge h.gc h.sep with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simpa [Box.step,ha,hb,h.ei,h.cj] using hs

theorem other (ha : A ∈ L) (hi : A.reads i) (hq : A.reads q) (ne : i ≠ q) :
    f q = none ∧ q ∈ n.U := by
  have hh := (h.old (List.mem_append_left _ ha)).1
  have hs := h.action _ hh
  have ni : A.dst ≠ i := fun e => h.fit.run.chain.sep (List.mem_append_left _ h.input)
    (mem_ids.mpr ⟨_,hh,e⟩)
  have he := h.sent (hi.refs hh _)
  have eq : f q = none := by
    cases ea : f q with
    | none => rfl
    | some l =>
      rcases Box.inputs hi hq ne with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;>
        simp [Box.step,e₁,e₂,ea,he,h.send ha hi,Ne.symm ni] at hs
  refine ⟨eq,?_⟩
  rcases List.mem_append.mp (h.fit.run.chain.cover _ (hq.refs hh _)) with hx | hx
  · exact hx
  obtain ⟨B,hb,rfl⟩ := mem_ids.mp hx
  have one := h.private₁ _ hh (h.send ha hi) _ hb hq eq
  rcases List.mem_cons.mp (h.perm.mem_iff.mp hb) with rfl | hm
  · rw [h.routed_gate] at eq
    contradiction
  rcases List.mem_append.mp hm with hl | hr
  · exact (h.passes hl eq).elim
  have fromH := List.count_pos_iff.mpr (h.live _ hr)
  have fromL := List.count_pos_iff.mpr (mem_arguments.mpr ⟨_,ha,hq⟩)
  rw [(refs_perm h.perm _).count_eq,refs,arguments_refs,List.count_cons,List.count_cons,
    List.count_append] at one
  omega

theorem top (pack : Packed n) (ha : A ∈ L) (hi : A.reads i) :
    ∃ q, A.reads q ∧ i ≠ q ∧ f q = none ∧ q ∈ n.U ∧ A.conj = true := by
  have hm := (h.old (List.mem_append_left _ ha)).1
  have ne := h.opt.different h.nonzero A hm
  have hu : i ∈ n.U := List.mem_append_left _ h.input
  rcases hi with rfl | rfl
  · obtain ⟨he,hb⟩ := h.other ha (.inl rfl) (.inr rfl) ne
    exact ⟨_,.inr rfl,ne,he,hb,pack _ hm hu hb⟩
  obtain ⟨he,hb⟩ := h.other ha (.inr rfl) (.inl rfl) ne.symm
  exact ⟨_,.inl rfl,ne.symm,he,hb,pack _ hm hb hu⟩

end LiftCore
end KnuthNet
