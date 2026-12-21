import KnuthConjecture.Network.PairHyperplane

set_option autoImplicit false

/-! # A matched triple cannot use either of the compared names -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

variable {c e' : Nat} {W : List Nat}

theorem TripleRow.apart (h : TripleRow σ n a q i j u r)
    (hp : p ∈ σ.S) (hc : c ∈ σ.S) (pi : p ≠ a i) (pj : p ≠ a j) (ci : c ≠ a i) (cj : c ≠ a j)
    (he : ∀ z, Shift σ z → z (a i) = z (a j) → z p = z c) : p = c := by
  obtain ⟨_,_,hh⟩ := h.restrict
  exact (same_dir (fun _ hz => he _ (hz.lift hh.first.sub.dom) (hh.same.shift_eq hz))).name
    hh.first.sub.inst (hh.outside hp pi pj) (hh.outside hc ci cj)

namespace TripleComparison
variable (h : TripleComparison σ τ ρ n a q i j u r)
include h

theorem old (hp : p ∈ ρ.S) : p ∈ σ.S := h.fee.trail.subset hp

theorem away (hp : p ∈ ρ.S) : p ≠ a u :=
  fun e => varying_coord h.second.sub.inst hp (e.symm ▸ h.point)

theorem one (hp : p ∈ ρ.S) (pi : p ≠ a i) (pj : p ≠ a j) : SingleSign σ ρ p := by
  intro l hl eq
  have ht := h.second.sub.inst
  have hv := h.inst.normal.realSub _ hl
  have hn : l ≠ a u := fun e => varying_coord ht hp (eq.symm.fixed (e.symm ▸ h.point))
  by_cases hm : l ∈ τ.S
  · exact eq.name ht (h.remains hm hn) hp
  have k (w) (hw : w ∈ σ.S) (ne : w ≠ l) : w ∈ τ.S :=
    h.first.one_lost h.fit.inst h.prices.1 (by decide) h.middle.noAux hv hm hw ne
  by_cases e : l = a i
  · subst l
    exact (pj ((eq.symm.trans (h.same.restrict h.second.sub.dom)).name ht hp
      (h.remains (k _ (h.reads _ h.right).1 h.ne.symm) h.swap.rotate.ne))).elim
  have e' : l = a j := Classical.byContradiction fun e' => hm (h.outside hv e e')
  subst l
  exact (pi ((eq.symm.trans (h.same.symm.restrict h.second.sub.dom)).name ht hp
    (h.remains (k _ (h.reads _ h.left).1 h.ne) h.rotate.ne))).elim

theorem outside_first (hr : Matched σ ρ (fun _ => false) (a u) [a i,p,c]) : False := by
  have ht := h.family'.clean
  have ai := ht.normal.realSub _ (hr.rel.real _ List.mem_cons_self)
  have hp := ht.normal.realSub _ (hr.rel.real p (by simp))
  have hc := ht.normal.realSub _ (hr.rel.real c (by simp))
  have nd := hr.rel.nd
  simp at nd
  have nj : a j ∉ ρ.S := fun e => h.ne ((h.same.restrict h.second.sub.dom).name
    h.second.sub.inst ai e)
  have pj : p ≠ a j := fun e => nj (e ▸ hp)
  have cj : c ≠ a j := fun e => nj (e ▸ hc)
  let l := parityOver [p,c,a u]
  have eq (z) (hz : Shift σ z) (he : z (a i) = z (a j)) : l z = z (a i) := by
    have := hr.phase _ ⟨hz,rfl,h.coherent he⟩
    change z (a u) = xor (z (a i)) (xor (z p) (xor (z c) false)) at this
    change xor (z p) (xor (z c) (xor (z (a u)) false)) = _
    rw [this]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  have agree (z) (he : l z = z (a u)) : z p = z c := by
    change xor (z p) (xor (z c) (xor (z (a u)) false)) = _ at he
    rw [Bool.xor_false,← Bool.xor_assoc] at he
    exact bxor_false145 (Bool.xor_left_inj.mp (he.trans (Bool.false_xor _).symm))
  apply nd.2
  rcases on_equal (parityOver_boolLinear _) eq with ha | hb
  · exact h.rotate.apart (h.old hp) (h.old hc) (Ne.symm nd.1.1) (h.away hp) (Ne.symm nd.1.2)
      (h.away hc) (fun _ hz e => agree _ ((ha _ hz).trans e))
  exact h.swap.rotate.apart (h.old hp) (h.old hc) pj (h.away hp) cj
    (h.away hc) (fun _ hz e => agree _ ((hb _ hz).trans e))

theorem avoids (hr : Matched σ ρ (fun _ => false) (a u) [p,e',c]) : a i ∉ [p,e',c] := by
  intro he
  simp at he
  rcases he with rfl | rfl | rfl
  · exact h.outside_first hr
  · exact h.outside_first (hr.perm (.swap _ _ _))
  exact h.outside_first (hr.perm (List.perm_middle (l₁ := [p,e'])))

end TripleComparison
end KnuthNet
