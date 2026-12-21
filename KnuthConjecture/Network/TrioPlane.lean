import KnuthConjecture.Network.TrioCompare

set_option autoImplicit false

/-! # The parity of three primary signs on a full blocking face -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure TrioPlane (σ τ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat) (r : Row)
    (t : Sig) (b : Bool) : Prop extends Trio σ n a q i j u r where
  value : Same σ.Dom (n.port q) t
  face : FullFace σ τ t b

namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h

theorem swap : TrioPlane σ τ n a q j i u r t b :=
  ⟨h.toTrio.swap,h.value,h.face⟩

theorem rotate : TrioPlane σ τ n a q i u j r t b :=
  ⟨h.toTrio.rotate,h.value,h.face⟩

theorem member : a i ∈ τ.Re := h.face.perm.mem_iff.mp h.real

theorem dir (hz : Shift σ z) : xor (z (a i)) (z (a j)) = xor (z (a u)) (t z) := by
  have rel := h.value.symm.trans (h.label.trans (((h.reads _ h.left).2.xor
    (h.reads _ h.right).2).xor (h.reads _ h.third).2))
  have eq := rel.diff (base σ) (dom_translate (base σ) hz)
  have he : t z = xor (xor (z (a i)) (z (a j))) (z (a u)) := by
    rw [h.face.linear.map_xor] at eq
    simpa [coord,xorDir,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc] using eq
  rw [he];simp [Bool.xor_left_comm,Bool.xor_comm]

theorem rel : Relates τ [a i,a j,a u] := by
  refine ⟨by simp [h.ne,h.rotate.ne,h.swap.rotate.ne],
    by simp [h.member,h.swap.member,h.rotate.swap.member],?_⟩
  intro l hl
  have hz := generator τ hl
  have dir := h.dir (Shift.lift hz h.face.sub.dom)
  rw [h.face.zero hz,Bool.xor_false] at dir
  simp [parityOver,← Bool.xor_assoc,dir]

theorem sign (x) : signBit τ x (a i) = signBit σ x (a i) := by
  simp [signBit,xorDir,h.face.signs _ h.member]

theorem phase (hx : τ.Dom x) :
    xor (signBit σ x (a i)) (signBit σ x (a j)) =
      xor (signBit σ x (a u)) (triple τ (a i) (a j) (a u)) := by
  have eq := h.rel.direction (difference_direction (base τ) hx)
  rw [← h.sign,← h.swap.sign,← h.rotate.swap.sign]
  simp only [parityOver,xorDir] at eq
  simp only [signBit,triple,parityOver,xorDir]
  simp only [List.foldr,Bool.xor_false] at eq ⊢
  have hp := congrArg (fun t => xor t (xor (xor (τ.sign (a i)) (x (a i)))
    (xor (τ.sign (a j)) (x (a j))))) eq.symm
  simpa [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc] using hp

theorem isolated {b' : Bool} (cmp : KnuthChart.Comparison σ ρ (a i) (a j) p b') :
    Isolated ρ (a u) := by
  intro v hv w hw
  apply Classical.byContradiction
  intro no
  have hu := (cmp.real _).mpr ⟨h.rotate.swap.real,h.swap.rotate.ne.symm⟩
  have pair : PairAt ρ (input11 (a u)) v w := ⟨hv,hw,fun k hk =>
    Classical.byContradiction fun e => no ⟨k,hk,e⟩⟩
  have he (z) (hz : Shift τ z) : z v = z w := by
    have hh := hz.lift h.face.sub.dom
    have eq := cmp.frequency (cmp.old _ hv) (cmp.old _ hw) h.rotate.swap.real
      (fun z hz => pair.dir (coordinateEvaluation_boolLinear _) hz) hh
    unfold xor11 at eq
    rw [h.dir hh,h.face.zero hz] at eq
    exact bxor_false145 (by simpa using eq)
  have same := Same.of_diff (f := coord v) (g := coord w)
    (fun x hx y hy => he _ (difference_direction hx hy))
  have real l hl := h.face.clean.normal.realSub l (h.face.perm.mem_iff.mp (cmp.old l hl))
  obtain ⟨r,hr,ho⟩ := cmp.clean.normal.nonzero _ (cmp.clean.normal.realSub _ hu)
  exact pair.ne hr ho (same.name h.face.sub.inst (real _ hv) (real _ hw))

end TrioPlane
end KnuthNet
