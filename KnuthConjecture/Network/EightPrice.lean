import KnuthConjecture.Network.EightFace

set_option autoImplicit false

/-! # Fixing the moving inputs removes at most four gates -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

open Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {w x : Bits} {L R : List Nat}

namespace Bad

variable (h : Bad σ n a w L R)
include h

theorem size : n.G.length = 8 := h.dimensions.2.1.trans (by rw [h.dim])

theorem inputs : n.X.length = 6 := h.dimensions.1.trans h.dim

theorem model : Nonempty (Model (slice σ n a w σ.x0) (target σ) n.v (n.X.filter (stays w))
    (apply3 major) trio) := by
  obtain ⟨i,j,k,hv⟩ := three h.stay.len
  obtain ⟨row,valid,eq,ans⟩ := h.sample σ.x0 (List.Perm.of_eq hv)
  have nd := h.fit.run.lin.inputs.filter (stays w)
  rw [hv] at nd
  obtain ⟨l,hl⟩ := index_list nd (V := trio) rfl
  refine ⟨row,valid,l,by rw [hv,hl],?_,ans⟩
  intro u hu
  obtain ⟨p,hp⟩ := h.read (List.mem_filter.mp hu).1
  refine ⟨p,fun t => ?_⟩
  rw [hp _ (valid t).1]
  obtain ⟨f,g,e⟩ := eq t
  simp only [trio,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hl
  simp only [hv,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl <;> simp only [f,g,e,hl]

theorem reads_bound : ((refs n.G n.o).filter (fun i => (n.X.filter w).contains i)).length ≤ 4 := by
  let D := slice σ n a w σ.x0
  obtain ⟨m⟩ := h.model
  have act := (h.toEquality.ordinary h.ordinary).1
  have sub : ∀ x, D x → σ.Dom x := fun _ hx => hx.1
  have ans := act.result.restrict sub
  have alive : ¬Fixed D (wire n.v n.o) :=
    fun e => m.varies majority.changes (ans.fixed e)
  have nd := act.nd.filter w
  have fix (i) (hi : i ∈ n.X.filter w) (_ : i ∉ ([] : List Nat)) : Fixed D (wire n.v i) :=
    ⟨n.v σ.x0 i,fun _ e => h.same hi (base σ) e⟩
  obtain ⟨H,r,ch,sound,ok,le,_⟩ := h.chain.mark_many (V := n.X.filter (stays w)) act.live
    (act.sound.restrict sub) alive List.filter_sublist.subset nd (by
      intro i
      simp only [List.mem_filter,stays]
      cases w i <;> simp) (by simp) (by simp) fix (by simp)
  have low := majority.cost ch sound (ans.trans ok) (act.nd.filter _) m
  rw [← count_over_subset nd]
  have := h.size
  omega

end Bad

end KnuthNet.Eight
