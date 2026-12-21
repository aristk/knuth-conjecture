import KnuthConjecture.Network.TrioProjection

set_option autoImplicit false

/-! # Two distinct positions for the common bit -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem before (hw : w ∈ l.X) : w ∈ k.X ∧ w ≠ j := by
  rw [h.merged.inputs] at hw
  exact (h.trace.run.lin.inputs.mem_erase_iff.mp hw).symm

theorem kleft : i ∈ k.X := by
  rw [h.trace.inputs,mem_omit,h.res.inputs]
  simp [h.left,h.distinct.2.1]

theorem kright : j ∈ k.X := by
  rw [h.trace.inputs,mem_omit,h.res.inputs]
  simp [h.right,h.distinct.2.2]

theorem common : i ∈ l.X := h.merged.inputs.symm ▸ (List.mem_erase_of_ne h.distinct.1).mpr h.kleft

theorem used (hw : w ∈ k.X) (hr : w ∈ r) : 0 < k.d w := by
  obtain ⟨hm,ne⟩ := h.trace.marked_off hw
  rw [h.res.inputs] at hm
  exact h.trace.used (h.restrict h.res) h.res.live h.zero hw
    (h.res.apart _ hr hm _ h.rotate.swap.in_row h.third (by simpa using ne)) (h.res.used _ hr hm)

theorem heavy_left : 2 ≤ l.d i := by
  rw [h.merged.uses h.kleft h.kright h.distinct.1]
  exact Nat.add_le_add (h.used h.kleft h.in_row) (h.used h.kright h.swap.in_row)

theorem outside (hm : Mounted ρ l a w y₁ y₂) :
    ∀ x ∈ [w,a y₁,a y₂], x ∉ [a i,a j,a u] := by
  have off (x) (hx : x ∈ l.X) (hd : l.d x = 1) : a x ≠ a i := by
    intro e
    have := h.labels.injective h.optimal (nonconstant h.clean (by have := h.lower;omega)) hx h.common e
    have := h.heavy_left
    grind
  intro x hx
  obtain ⟨_,nj,nu⟩ := (h.real_all _).mp (hm.direct.rel.real _ hx)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · have ne : x ≠ a i := fun e => hm.unread (List.mem_map.mpr ⟨_,h.common,e.symm⟩)
    simp [ne,nj,nu]
  · simp [off _ hm.left hm.first,nj,nu]
  simp [off _ hm.right hm.second,nj,nu]

theorem unread (hm : Mounted ρ l a w y₁ y₂) : w ∉ n.X.map a := by
  intro hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  have ne := h.outside hm _ List.mem_cons_self
  simp at ne
  exact hm.unread (List.mem_map.mpr ⟨x,h.merged.inputs.symm ▸
    (List.mem_erase_of_ne (show x ≠ j from fun e => ne.2.1 (congrArg a e))).mpr
      (by rw [h.trace.inputs,mem_omit,h.res.inputs];simp [hx,show x ≠ u from
        fun e => ne.2.2 (congrArg a e)]),rfl⟩)

theorem mount (hm : Mounted ρ l a w y₁ y₂) : Mounted ρ k a w y₁ y₂ := by
  have nx : y₁ ≠ i := by rintro rfl;have := h.heavy_left;have := hm.first;omega
  have ny : y₂ ≠ i := by rintro rfl;have := h.heavy_left;have := hm.second;omega
  have ⟨kx,nj⟩ := h.before hm.left
  have ⟨ky,nj'⟩ := h.before hm.right
  refine ⟨kx,ky,hm.direct,?_,by rw [← h.merged.degree hm.left nx nj,hm.first],
    by rw [← h.merged.degree hm.right ny nj',hm.second],?_⟩
  · intro hn
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hn
    exact h.unread hm (List.mem_map.mpr ⟨_,h.res.inputs ▸ (h.trace.marked_off hx).1,he⟩)
  obtain ⟨g,hg,hc,gx,gy⟩ := hm.shared
  rw [h.merged.gates] at hg
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hg
  refine ⟨A,ha,hc,?_,?_⟩
  · exact gx.imp (fun e => ((replaceName.eq nx _).mp e.symm).1.symm)
      (fun e => ((replaceName.eq nx _).mp e.symm).1.symm)
  exact gy.imp (fun e => ((replaceName.eq ny _).mp e.symm).1.symm)
    (fun e => ((replaceName.eq ny _).mp e.symm).1.symm)

end TrioProjection
end KnuthNet
