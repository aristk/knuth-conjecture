import KnuthConjecture.Network.TrianglePorts
import KnuthConjecture.Network.SixTriangle

set_option autoImplicit false

/-! # The triangle part of the equality statement -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {W : List Nat} {u i j t : Nat}

def Located (σ : State145) (n : Net) (a : Nat → Nat) (t : Nat) : Prop :=
  ∃ u i j, Mounted σ n a u i j ∧ t ∈ [u,a i,a j]

def Ports (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∀ t ∈ σ.Re, ¬Isolated σ t → Located σ n a t

def PortStep (σ : State145) : Prop := ∀ n a, Equality σ n a → Ports σ n a

theorem Mounted.located (h : Mounted σ n a u i j) (ht : t ∈ [u,a i,a j]) :
    Located σ n a t := ⟨_,_,_,h,ht⟩

theorem Mounted.swap (h : Mounted σ n a u i j) : Mounted σ n a u j i := by
  obtain ⟨g,hg,hc,hi,hj⟩ := h.shared
  exact ⟨h.right,h.left,h.direct.swap,h.unread,h.second,h.first,g,hg,hc,hj,hi⟩

theorem Mounted.single (h : Mounted σ n a u i j) (hi : Inst37 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) : Ports σ n a := by
  intro t ht hn
  obtain ⟨r,s,hr⟩ := triangle_of_linked hi ht hn
  exact h.located (hr.single_sub hi hd h.direct.rel (by simp) List.mem_cons_self)

theorem Ports.adjustments (h : Ports σ n a) (hi : Inst37 σ) :
    ∃ c : Nat → Int, ∀ t ∈ σ.Re, Adjustment σ t (c t) := by
  have ex (t) : ∃ v, t ∈ σ.Re → Adjustment σ t v := by
    by_cases hm : t ∈ σ.Re
    · by_cases hf : Isolated σ t
      · exact ⟨0,fun _ => Adjustment.lone hf⟩
      obtain ⟨_,_,_,hh,ht⟩ := h t hm hf
      exact ⟨_,fun _ => hh.direct.adjust hi ht⟩
    exact ⟨0,fun e => (hm e).elim⟩
  exact ⟨fun t => Classical.choose (ex t),fun t => Classical.choose_spec (ex t)⟩

theorem Ports.hit (h : Ports σ n a) (hi : Inst37 σ) (ht : ¬TriangleFree σ) :
    HitTriangle σ n a := by
  obtain ⟨t,_,_,hr⟩ := exists_triple hi ht
  obtain ⟨_,_,_,h',_⟩ := h t (hr.real _ List.mem_cons_self) hr.not_isolated
  exact h'.hit

theorem PortStep.hit (h : PortStep σ) (hi : Inst37 σ) (ih : Below Lower σ) : HitStep σ := by
  apply hitStep_of_basic hi ih
  intro _ _ ht n a he
  exact (h n a he).hit hi ht

theorem DirectRead.mounted (h : DirectRead σ n a W u i j)
    (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ) : Mounted σ n a u i j :=
  ⟨h.left,h.right,h.direct,h.unread,h.once,h.swap.once,h.shared ih hp⟩

theorem Equality.one_relation (h : Equality σ n a)
    (ih : Below BalanceStep σ) (hp : 18 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hd : σ.Re.length = σ.Fp.length + 1)
    (ht : ¬TriangleFree σ) : Aligned σ ∧ Ports σ n a := by
  obtain ⟨u,i,j,hm⟩ : ∃ u i j, Mounted σ n a u i j := by
    by_cases he : phi11 σ = 18
    · exact h.mounted_eighteen he hk ht
    obtain ⟨i,hi,j,hj,u,hu,_⟩ := h.unique_triangle hp hd ht
    obtain ⟨W,hw⟩ := hu.rel.remainder
    have hh : DirectRead σ n a W u i j := ⟨h,hp,hk,hi,hj,hu,hw⟩
    exact ⟨_,_,_,hh.mounted ih (by have := phi_even11 σ; omega)⟩
  obtain ⟨W,hw⟩ := hm.direct.rel.remainder
  have hh : DirectRead σ n a W u i j := ⟨h,hp,hk,hm.left,hm.right,hm.direct,hw⟩
  exact ⟨hh.aligned ih,hm.single h.inst hd⟩

#print axioms Equality.one_relation

end KnuthNet
