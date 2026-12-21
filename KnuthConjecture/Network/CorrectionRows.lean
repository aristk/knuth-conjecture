import KnuthConjecture.Network.MixedControl

set_option autoImplicit false

/-! # Lifting rows and ports after contracting both corrections -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

structure DoubleRow (n : Net) (q : Nat) (r : Row) (x y α β : Nat) (S T : Row) (R : Rows) : Prop where
  left : S.Perm [q,α,x]
  right : T.Perm [q,β,y]
  rows : (n.R.erase r).Perm (S::T::R)
  clean : q ∉ R.flatten
  quiet : q ∉ refs n.G n.o

variable {L : Row}
namespace DoubleRow
variable (dr : DoubleRow n q r x y α β s L R)
include dr

theorem first : s ∈ n.R.erase r := dr.rows.mem_iff.mpr (by simp)

theorem second : L ∈ n.R.erase r := dr.rows.mem_iff.mpr (by simp)

theorem rest (he : W ∈ R) : W ∈ n.R :=
  List.mem_of_mem_erase (dr.rows.mem_iff.mpr (by simp [he]))

theorem perm (hr : r ∈ n.R) : n.R.Perm (r::s::L::R) :=
  (List.perm_cons_erase hr).trans (dr.rows.cons _)

end DoubleRow


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem projected_rows (dr : DoubleRow n q r x y α β s L R) :
    ∃ d : Nat → Nat, z.R.Perm (R.map (List.map d)) ∧
      ∀ l ∈ R.flatten, merged f i j l = some (d l) := by
  obtain ⟨g,red,eq⟩ := h.trace.reduction
  have wide (s) (hs : s ∈ R) : 3 ≤ s.length := h.basic.normal.wide s (dr.rest hs)
  have old : R.map (omitNames [q]) = R := by
    refine List.map_congr_left (g := id) (fun s hs => ?_) |>.trans (List.map_id _)
    refine List.filter_eq_self.mpr ?_
    intro l hl
    have ne : q ≠ l := fun e => dr.clean (List.mem_flatten.mpr ⟨_,hs,e ▸ hl⟩)
    simp [Ne.symm ne]
  have two {s : Row} (hs : s ∈ n.R.erase r) {a b : Nat} (perm : s.Perm [q,a,b]) :
      (omitNames [q] s).length = 2 := by
    have := length_omit_sub (M := [q]) (by simp [perm.mem_iff])
      (by simp) (h.basic.normal.distinct _ (List.mem_of_mem_erase hs))
    rw [perm.length_eq] at this
    simp at this
    omega
  have filtered := (dr.rows.map (omitNames [q])).filter (fun r => decide (3 ≤ r.length))
  simp only [List.map_cons,old] at filtered
  have keep : R.filter (fun r => decide (3 ≤ r.length)) = R :=
    List.filter_eq_self.mpr (fun _ hl => decide_eq_true (wide _ hl))
  simp [two dr.first dr.left,two dr.second dr.right,keep] at filtered
  have hm := red.shape.trans (filtered.map (List.map g))
  refine ⟨replaceName i j ∘ g,?_,?_⟩
  · rw [h.rename.rows]
    simpa [List.map_map,Function.comp_def] using hm.map (List.map (replaceName i j))
  intro l hl
  obtain ⟨s,hs,ls⟩ := List.mem_flatten.mp hl
  have hu := h.run.lin.rows _ (List.mem_flatten.mpr ⟨s,dr.rows.mem_iff.mpr (by simp [hs]),ls⟩)
  have nq : l ≠ q := fun e => dr.clean (List.mem_flatten.mpr ⟨_,hs,e ▸ ls⟩)
  exact merged.name.mpr ⟨_,eq _ hu (by simp [nq]),rfl⟩

theorem gate_image (quiet : q ∉ refs n.G n.o) (hc : C ∈ n.G) :
    ∃ A ∈ k.G, C.image (merged f i j) = some A := by
  obtain ⟨u,v,ea,eb,hm⟩ := h.trace.image h.run.chain h.diff h.zero hc
    (fun e => quiet (e.refs hc _))
  refine ⟨replaceBox i j {C with a := u, b := v},?_,merged.image (by simp [Box.image,ea,eb])⟩
  rw [h.gates,h.rename.gates]
  exact List.mem_map_of_mem hm

theorem sole_before (quiet : q ∉ refs n.G n.o) (ha : Sole k.G k.o y A)
    (im : C.image (merged f i j) = some A) (hc : C ∈ n.G) (ef : merged f i j β = some y) :
    Sole n.G n.o β C := by
  refine ⟨?_,?_⟩
  · intro eq
    have out : merged f i j n.o = some k.o :=
      merged.name.mpr ⟨_,h.trace.output,(h.output.trans h.rename.output).symm⟩
    exact ha.out (Option.some.inj (ef.symm.trans (eq ▸ out)))
  intro E he eb
  obtain ⟨B,hb,im'⟩ := h.gate_image quiet he
  obtain rfl := ha.only _ hb (Box.reads.push im' eb ef)
  exact h.fit.run.chain.same_box he hc
    ((Box.of_image im').2.2.1.trans (Box.of_image im).2.2.1.symm)

end PairTrace
end KnuthNet
