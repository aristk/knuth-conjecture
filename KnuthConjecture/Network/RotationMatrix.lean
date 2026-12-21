import KnuthConjecture.Network.RotationRows

set_option autoImplicit false

/-! # Changing the private correction into a sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def Net.rotatePair (n : Net) (q x y β c : Nat) (r S : Row) (R : Rows) : Net :=
  {n with R := r::S::[β,x,y]::[c,β,q]::R, v := fun v t =>
    if t = β then xor (n.v v x) (n.v v y) else n.v v t}

variable {S L M' : Row}

namespace Rotation
variable (h : Rotation σ n a q i j r p x y α β c S L M' R g)
include h

theorem left_aux : α ∈ n.Y := (h.first.aux h.turn h.fit.run.lin).1
theorem right_aux : β ∈ n.Y := (h.second.aux h.turn h.fit.run.lin).1

theorem clean (l) (hl : l ∈ r::S::R) : β ∉ l ∧ l ∈ n.R := by
  have nd := h.distinct
  simp at nd
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨by simp [h.row.mem_iff,Ne.symm nd.1.2.1,Ne.symm (h.fit.run.lin.sep h.left h.right_aux),
      Ne.symm (h.fit.run.lin.sep h.right h.right_aux)],h.turn.row⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨by simp [h.firstRow.mem_iff,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1,
      Ne.symm (h.fit.run.lin.sep h.dx h.right_aux)],h.rows.mem_iff.mpr (by simp)⟩
  exact ⟨fun e => h.absent (List.mem_flatten.mpr ⟨_,hl,e⟩),h.rows.mem_iff.mpr (by simp [hl])⟩

theorem detect : Detect n.Y (r::S::[β,x,y]::[c,β,q]::R) := by
  intro w hw he
  have zero {l} (hl : l ∈ n.X) : w l = false :=
    hw _ (fun h' => h.fit.run.lin.out h' hl)
  have old {s} (hs : s ∈ r::S::R) : parityOver s w = false := by
    apply he
    simp at hs ⊢
    grind
  have hq := old (s := r) (by simp)
  have ha := old (s := S) (by simp)
  have hb := he [β,x,y] (by simp)
  have hc := he [c,β,q] (by simp)
  rw [par_perm h.row] at hq
  rw [par_perm h.firstRow] at ha
  simp [parityOver,zero h.left,zero h.right,zero h.dx,zero h.dy] at hq hb
  simp [parityOver,hq,hb,zero h.dx] at ha hc
  apply h.fit.run.lin.square.det w hw
  intro s hs
  have mem := h.rows.mem_iff.mp hs
  by_cases e : s = L
  · rw [e,par_perm h.secondRow]
    simp [parityOver,hq,hb,zero h.dy]
  by_cases e' : s = M'
  · subst s
    apply par_zero
    intro l hl
    have := h.subset hl
    simp at this
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact zero h.dx
    · exact zero h.dy
    · exact ha
    · exact hb
    exact hc
  exact old (by simp at mem ⊢;grind)

theorem lin : Lin n.X n.Y (r::S::[β,x,y]::[c,β,q]::R) n.P := by
  refine ⟨h.fit.run.lin.names,?_,h.fit.run.lin.ports,⟨h.fit.run.lin.square.cols,?_,h.detect⟩⟩
  · intro l hl
    obtain ⟨s,hs,ls⟩ := List.mem_flatten.mp hl
    by_cases old : s ∈ r::S::R
    · exact h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,(h.clean _ old).2,ls⟩)
    have mem : s = [β,x,y] ∨ s = [c,β,q] := by simp at hs old;grind
    rcases mem with rfl | rfl <;> simp at ls <;> rcases ls with rfl | rfl | rfl <;>
      simp [h.dx,h.dy,h.mix,h.right_aux,h.turn.aux]
  rw [← h.fit.run.lin.square.size,h.rows.length_eq]
  rfl

theorem wide : ∀ s ∈ r::S::[β,x,y]::[c,β,q]::R, 3 ≤ s.length := by
  intro s hs
  by_cases old : s ∈ r::S::R
  · exact h.basic.normal.wide _ (h.clean _ old).2
  have mem : s = [β,x,y] ∨ s = [c,β,q] := by simp at hs old;grind
  rcases mem with rfl | rfl <;> simp

end Rotation
end KnuthNet
