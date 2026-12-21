import KnuthConjecture.Network.PassSensitivity

set_option autoImplicit false

/-! # Both projections of a six-unit pivot have an obstruction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "F" => cut11 σ t p false

theorem free_after (pack : Packed n) : TriangleFree F := by
  apply Classical.byContradiction
  intro ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc,lift⟩ := h.conditional pack ht
  exact hc.impossible (lift hc.balanced_after)

theorem balanced_after (pack : Packed n) (b : Bool) : Balanced (cut11 σ t p b) := by
  apply (h.aligned b).balanced (h.full b).clean
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,hr⟩ := exists_triple (h.full b).clean no
  exact ((h.full b).parallel (h.full false) hr).not_free (h.free_after pack)

theorem balanced (pack : Packed n) : Balanced σ :=
  (h.full false).lift_balance (h.balanced_after pack false)

theorem no_la (pack : Packed n) : ¬LA k := by
  rintro ⟨w,hw,hi,_⟩
  have he := h.eq false
  obtain ⟨z,hz,hf⟩ := balanced_flip he.fit.inst (h.balanced_after pack false)
  have ne : z ≠ fun _ => false := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_length_pos (show 0 < (F).Fp.length by
      have := h.rank false; have := h.six; omega)
    intro e
    have := hf _ (real_of_mem he.inst (he.inst.normal.pivotsSub _ hl))
    rw [e] at this
    contradiction
  exact h.no_symmetry ⟨_,hz,ne,w,hw,fun i hi' =>
    (hi i hi').trans (hf _ (he.read_real (List.mem_map_of_mem hi'))).symm⟩

theorem obstruction (pack : Packed n) (b : Bool) : Obstructed (cut11 σ t p b) k a :=
  (h.eq b).obstructed (h.below.earlier (by have := h.rank b;omega))
    (h.balanced_after pack b) (h.no_la pack)

theorem exposed (pack : Packed n) : ¬AndPorts k :=
  fun hp => h.no_la pack ((h.eq false).labels_all (h.obstruction pack false).below
    (h.below.symmetry _ (h.full false).clean (by have := h.rank false;omega))
    (h.balanced_after pack false) hp)

end TwinPivot
#print axioms TwinPivot.obstruction
end KnuthNet
