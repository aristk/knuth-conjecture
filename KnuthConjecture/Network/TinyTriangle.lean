import KnuthConjecture.Network.FaceNet

set_option autoImplicit false

/-! # The four-dimensional triangle has a private AND pair -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

namespace FaceNet
variable (h : FaceNet σ n a)
include h

theorem tiny (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5) (hn : ¬Relates σ σ.Re) :
    Aligned σ ∧ ∃ u i j, Mounted σ n a u i j := by
  have hi := h.inst
  have hp : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm]; decide
  obtain ⟨hl,_,u,x,y,he,hr⟩ := five_witness hi hd hm hn h.opt h.basic h.reads
    (by have := h.price; omega)
  refine ⟨hl,?_⟩
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp (he.sub hr x (by simp))
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (he.sub hr y (by simp))
  have hg := he.direct_one hi (by omega)
  have hu := (List.nodup_cons.mp (hr.nodup_iff.mp hi.normal.Renodup)).1
  have di := (h.once hi' hg hu).1
  have dj := (h.once hj hg.swap hu).1
  have pair := triangle_pair hi (by omega) (by omega) (by omega) h.opt h.basic h.reads
    (by have := h.price; omega) hi' hj hg hu
  exact ⟨u,i,j,hi',hj,hg,hu,di,dj,pair⟩

end FaceNet
end KnuthNet
