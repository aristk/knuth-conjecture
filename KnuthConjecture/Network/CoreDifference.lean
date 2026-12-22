import KnuthConjecture.Network.PairDifference

set_option autoImplicit false

/-! # The joint flip remains detectable in the pruned program -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

namespace TwoCore

variable (h : TwoCore σ n a q i j r p b g T w H L)
include h

local notation "N" => n.coreNet q r g T H

theorem unused (ha : A ∈ L) :
    A.dst ∉ g.dst :: T.dst :: n.U ∧ A.dst ∉ ids H ∧ A.dst ∉ refs H n.o := by
  have ha' := List.mem_append_left H ha
  have hn := (h.perm.map Box.dst).nodup_iff.mp h.fit.run.chain.nd
  obtain ⟨hg,ht,ep⟩ := (show g.dst ∉ T.dst :: ids (L ++ H) ∧ T.dst ∉ ids (L ++ H) ∧
      (ids (L ++ H)).Nodup from by simpa [ids,List.nodup_cons] using hn)
  have he := mem_ids.mpr (show ∃ a ∈ L ++ H, a.dst = A.dst from ⟨_,ha',rfl⟩)
  have no : A.dst ∉ g.dst :: T.dst :: n.U := by
    intro e
    rcases List.mem_cons.mp e with e | e
    · exact hg (List.mem_cons_of_mem _ (e ▸ he))
    rcases List.mem_cons.mp e with e | e
    · exact ht (e ▸ he)
    exact h.fit.run.chain.sep e (mem_ids.mpr ⟨_,h.perm.mem_iff.mpr (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ ha')),rfl⟩)
  have opp : A.dst ∉ ids H := by
    rw [ids,List.map_append] at ep
    exact fun e => (List.nodup_append.mp ep).2.2 _ (List.mem_map.mpr ⟨_,ha,rfl⟩) _ e rfl
  exact ⟨no,opp,fun e => opp ((List.mem_append.mp (h.core.cover _ e)).resolve_left no)⟩

theorem lost (ha : A ∈ L) :
    L = [A] ∧ (A.reads i ∨ A.reads j) ∧ (g.reads A.dst ∨ T.reads A.dst) ∧ A.conj = false := by
  have ll : L.length = 1 := by
    have := h.budget.2.1
    have := List.length_pos_of_mem ha
    omega
  have ea : L = [A] := by
    obtain ⟨y,e⟩ := List.length_eq_one_iff.mp ll
    rw [e] at ha
    exact (List.mem_singleton.mp ha).symm ▸ e
  have mem := h.perm.mem_iff.mpr (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left H ha)))
  have arg : A.reads i ∨ A.reads j := by
    have pos : 0 < (arguments L).count i + (arguments L).count j := by
      have := h.budget
      have := h.position
      have := h.flip_pair.position
      omega
    by_cases e : 0 < (arguments L).count i
    · obtain ⟨t,ht,hr⟩ := mem_arguments.mp (List.count_pos_iff.mp e)
      rw [ea] at ht
      exact .inl ((List.mem_singleton.mp ht) ▸ hr)
    obtain ⟨t,ht,hr⟩ := mem_arguments.mp (List.count_pos_iff.mp (by omega : 0 < (arguments L).count j))
    rw [ea] at ht
    exact .inr ((List.mem_singleton.mp ht) ▸ hr)
  refine ⟨ea,arg,?_,arg.elim (h.linear_i mem) (h.flip_pair.linear_i mem)⟩
  have hv := (refs_perm h.perm n.o).mem_iff.mp (h.opt.live _ mem)
  rw [ea] at hv
  have := h.fit.run.chain.no_self mem
  have := (h.unused ha).2.2
  simp only [List.cons_append,List.nil_append,refs,List.mem_cons] at hv
  unfold Box.reads at *
  grind

theorem no_core_flip {δ : Bits}
    (hi : ∀ l ∈ n.U, δ l = false) (ho : δ n.o = false)
    (hg : δ g.dst = true) (ht : δ T.dst = true) (hs : ∀ a ∈ H, a.valid δ) : False := by
  by_cases hn : L = []
  · apply h.no_difference hi ho hg ht
    intro t he ng nt
    apply hs
    have hm := h.perm.mem_iff.mp he
    simpa [hn,ng,nt] using hm
  obtain ⟨A,ha⟩ := List.exists_mem_of_ne_nil L hn
  obtain ⟨ea,_,_,lin⟩ := h.lost ha
  obtain ⟨hu,hd,hf⟩ := h.unused ha
  simp only [List.mem_cons,not_or] at hu
  let f := fun l => if l = A.dst then xor (δ A.a) (δ A.b) else δ l
  have old (l) (hl : l ∈ refs H n.o) : f l = δ l := ite_eq_right (show l ≠ A.dst from fun e => hf (e ▸ hl))
  apply h.no_difference (δ := f) (fun l hl => (ite_eq_right (show l ≠ A.dst from fun e =>
    hu.2.2 (e ▸ hl))).trans (hi _ hl)) ((old _ (answer_ref _ _)).trans ho)
    (by simp [f,Ne.symm hu.1,hg]) (by simp [f,Ne.symm hu.2.1,ht])
  intro t he ng nt
  have hm := h.perm.mem_iff.mp he
  rw [ea] at hm
  have hm' : t = A ∨ t ∈ H := by simpa [ng,nt] using hm
  rcases hm' with rfl | hm'
  · obtain ⟨n₁,n₂⟩ := not_or.mp (h.fit.run.chain.no_self he)
    simp [Box.valid,f,lin,Ne.symm n₁,Ne.symm n₂]
  obtain ⟨e₁,e₂⟩ := box_refs hm' n.o
  rw [Box.valid,old _ (h.live _ hm'),old _ e₁,old _ e₂]
  exact hs _ hm'

theorem not_answer : g.dst ≠ n.o := by
  intro e
  have hh := h.fixed
  rw [e] at hh
  exact h.varies ((h.fit.run.result.restrict (fun _ hx => hx.1)).fixed hh)

theorem reader : ∃ t ∈ H, t.reads g.dst ∧ t.conj = false ∧ Sole H n.o g.dst t := by
  rcases of_ref h.seen with e | ⟨t,ht,hr⟩
  · exact (h.not_answer e).elim
  exact ⟨_,ht,hr,h.passes (h.old ht).1 hr,sole_of_count ht hr h.budget.1⟩

theorem no_joint (ht : A ∈ H) (hg : A.reads g.dst) (hh : A.reads T.dst) : False := by
  let δ : Bits := fun i => decide (i = g.dst ∨ i = T.dst)
  apply h.no_core_flip (δ := δ) (fun l hl => by
    simp [δ,h.internal_id _ hl,h.swap.internal_id _ hl])
    (by simp [δ,Ne.symm h.not_answer,Ne.symm h.swap.not_answer]) (by simp [δ]) (by simp [δ])
  intro t he
  have hd : δ t.dst = false := by
    have hu : t.dst ∉ g.dst :: T.dst :: n.U := fun e => h.core.sep e (mem_ids.mpr ⟨_,he,rfl⟩)
    simp only [List.mem_cons,not_or] at hu
    simp [δ,hu.1,hu.2.1]
  by_cases e : t = A
  · subst t
    have lin := h.passes (h.old ht).1 hg
    rcases Box.inputs hg hh h.distinct with ⟨e,f⟩ | ⟨e,f⟩ <;>
      (rw [Box.valid,hd];simp [lin,e,f,δ])
  obtain ⟨e₁,e₂⟩ := not_or.mp (show ¬t.reads g.dst from
    fun h' => e ((sole_of_count ht hg h.budget.1).only _ he h'))
  obtain ⟨e₃,e₄⟩ := not_or.mp (show ¬t.reads T.dst from
    fun h' => e ((sole_of_count ht hh h.swap.budget.1).only _ he h'))
  rw [Box.valid,hd]
  simp [δ,Ne.symm e₁,Ne.symm e₂,Ne.symm e₃,Ne.symm e₄]

theorem apart : Apart [g.dst,T.dst] H := by
  intro a ha e f
  have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.old ha).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e f
  rcases e with e | e <;> rcases f with f | f
  · exact ne (e.trans f.symm)
  · exact h.no_joint ha (.inl e.symm) (.inr f.symm)
  · exact h.no_joint ha (.inr f.symm) (.inl e.symm)
  exact ne (e.trans f.symm)

end TwoCore
end KnuthNet
