import KnuthConjecture.Network.OneTriangle
import KnuthConjecture.Network.TriangleLabels

set_option autoImplicit false

/-! # The location of the triangular pair at potential eighteen -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145}

theorem Equality.mounted_eighteen {n : Net} {a : Nat → Nat} (h : Equality σ n a)
    (hp : phi11 σ = 18) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (ht : ¬TriangleFree σ) :
    ∃ u i j, Mounted σ n a u i j := by
  have hi := h.inst
  have hq : 18 ≤ phi11 σ := by omega
  have he := hp
  rw [phi11,hi.noAux] at he
  have := phi_le h.fit.inst
  have hd : σ.Fp.length = 5 := by omega
  have hm : σ.Re.length = 6 := by omega
  obtain ⟨i,hi',j,hj,u,hg,hr,di,dj⟩ := h.unique_triangle hq (by omega) ht
  have hu := (List.nodup_cons.mp (hr.nodup_iff.mp hi.normal.Renodup)).1
  have pair := triangle_pair hi (by omega) (by omega) (by omega) h.opt h.basic h.reads
    (by have := h.price; omega) hi' hj hg hu
  exact ⟨u,i,j,hi',hj,hg,hu,di,dj,pair⟩

#print axioms Equality.mounted_eighteen

end KnuthNet
