import KnuthConjecture.Network.HeavyDisplay
import KnuthConjecture.Network.HeavyTable
import KnuthConjecture.Network.HiddenSection

set_option autoImplicit false

/-! # Removing the last read case at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {W : List Nat} {u q s : Nat}

theorem ReadTriangle.twenty (h : ReadTriangle σ n a W u q s) (hp : phi11 σ = 20)
    (hd : σ.Fp.length = 6) (ib : Below BalanceStep σ) (ip : Below PortStep σ) :
    HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨d,hd,R,he⟩ := h.cube_table hp hd hn ib ip
  rcases he with ⟨sub,yes⟩ | ⟨sub,yes⟩
  · exact Bool.false_ne_true ((Heavy.large d hd).symm.trans (subChoices.sound sub yes))
  change R.Sublist (Heavy.short d) at sub
  by_cases lt : R.length < 5
  · exact Bool.false_ne_true ((Heavy.smaller d hd).symm.trans
      (subChoices.sound sub (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,yes⟩)))
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt lt))
  rw [eq] at yes
  exact Bool.false_ne_true ((Heavy.small d hd).symm.trans (Bool.and_eq_true_iff.mp yes).2)

theorem ReadTriangle.index_five (h : ReadTriangle σ n a W u q s) (hn : ¬HasDirect σ)
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) :
    σ.Re.length + 5 ≤ 2 * σ.Fp.length := by
  have hp := h.big
  have hk := h.index4
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11,h.inst.noAux]; simp
  by_cases he : σ.Re.length + 4 = 2 * σ.Fp.length
  · by_cases hv : 22 ≤ phi11 σ
    · exact (hn (h.four hv he ip)).elim
    exact (hn (h.twenty (by omega) (by omega) ib ip)).elim
  omega

theorem Equality.isolated_or_read (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) :
    IsolatedReads σ n a ∨ ∃ W u q s, ReadTriangle σ n a W u q s := by
  apply Classical.or_iff_not_imp_right.mpr
  intro hn
  refine ⟨h,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro he
  obtain ⟨i,j,hr⟩ := triangle_of_linked h.inst (h.read_real ht) he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨_,_,_,hh⟩ := h.read_triangle hp hk hq hr
  exact hn ⟨_,_,_,_,hh⟩

theorem Equality.direct_twenty (h : Equality σ n a) (ht : ¬TriangleFree σ)
    (hp : phi11 σ = 20) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) : HasDirect σ := by
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11,h.inst.noAux]; simp
  rcases h.isolated_or_read (by omega) hk with he | ⟨_,_,_,_,he⟩
  · have := he.length ht
    omega
  apply Classical.byContradiction
  intro hn
  have := he.index_five hn ib ip
  have := phi_le h.fit.inst
  exact ht (independent_free h.inst (by omega))

#print axioms ReadTriangle.index_five
#print axioms Equality.direct_twenty

end KnuthNet
