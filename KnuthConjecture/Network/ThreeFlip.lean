import KnuthConjecture.Network.MergedOutside

set_option autoImplicit false

/-! # A free pair among three coordinates in codimension one -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem flip_of_three (hi : Inst37 σ) (hl : σ.Re.length ≤ σ.Fp.length + 1)
    (nd : [i,j,u].Nodup) (hs : [i,j,u] ⊆ σ.Re) :
    FlipPair σ i j ∨ FlipPair σ i u ∨ FlipPair σ j u := by
  obtain ⟨W,perm⟩ := split_subset hi.normal.Renodup nd hs
  apply Classical.byContradiction
  intro hn
  have rank := length_of_forms (inst11_of_inst37 hi) (parityOver [i,j,u] :: W.map coord) (by
    intro l hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact parityOver_boolLinear _
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact coordinateEvaluation_boolLinear _) (by
    intro z hz he
    have e := he _ List.mem_cons_self
    have off (p) (hp : p ∈ W) : z p = false :=
      he _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
    have cover (p) (hp : p ∈ σ.Re) : p = i ∨ p = j ∨ p = u ∨ z p = false := by
      rcases List.mem_append.mp (perm.mem_iff.mp hp) with hm | hm
      · simp at hm
        exact hm.imp_right (fun h => h.imp_right Or.inl)
      exact .inr (.inr (.inr (off _ hm)))
    change xor (z i) (xor (z j) (xor (z u) false)) = false at e
    -- Even parity leaves either no changed sign or a pair.
    rw [Bool.xor_false] at e
    have ij := bxor_false145 e
    by_cases eu : z u = false
    · rw [eu, Bool.xor_false] at ij
      by_cases ej : z j = false
      · have ei := ij.trans ej
        exact hz.zero_of_real hi (fun p hp => by rcases cover _ hp with rfl|rfl|rfl|h <;> assumption)
      have ej' : z j = true := by simpa using ej
      exact (hn (.inl ⟨z,hz,ij.trans ej',ej',fun p hp pi pj =>
        (((cover _ hp).resolve_left pi).resolve_left pj).elim (fun e => e.symm ▸ eu) id⟩)).elim
    have eu' : z u = true := by simpa using eu
    rw [eu', Bool.xor_true] at ij
    by_cases ej : z j = false
    · have ei : z i = true := by simp [ij,ej]
      exact (hn (.inr (.inl ⟨z,hz,ei,eu',fun p hp pi pu =>
        ((cover _ hp).resolve_left pi).elim (fun e => e.symm ▸ ej)
          (fun h => h.resolve_left pu)⟩))).elim
    have ej' : z j = true := by simpa using ej
    have ei : z i = false := by simp [ij,ej']
    exact (hn (.inr (.inr ⟨z,hz,ej',eu',fun p hp pj pu =>
      ((cover _ hp).imp_right (fun h => ((h.resolve_left pj).resolve_left pu))).elim
        (fun e => e.symm ▸ ei) id⟩))).elim)
  have := perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at rank this
  omega

theorem TripleRow.order (h : TripleRow σ n a q i j u r) :
    ∃ i j u, TripleRow σ n a q i j u r ∧ (phi11 σ = 22 → FlipPair σ (a i) (a j)) := by
  by_cases eq : phi11 σ = 22
  · have hl : σ.Re.length ≤ σ.Fp.length + 1 := by
      have := h.index
      rw [phi11,h.inst.noAux] at eq
      omega
    rcases flip_of_three h.inst hl (show [a i,a j,a u].Nodup by
      simp [h.ne,h.rotate.ne,h.swap.rotate.ne]) (by simp [h.real,h.swap.real,h.rotate.swap.real])
      with h1 | h2 | h3
    · exact ⟨_,_,_,h,fun _ => h1⟩
    · exact ⟨_,_,_,h.rotate,fun _ => h2⟩
    exact ⟨_,_,_,h.swap.rotate,fun _ => h3⟩
  exact ⟨_,_,_,h,fun e => (eq e).elim⟩

namespace TripleComparison
variable (h : TripleComparison σ τ ρ n a q i j u r)
include h

theorem survived (hi : a i ∈ τ.S) : a i ∈ ρ.S := h.remains hi h.rotate.ne

theorem no_relation (hi : a i ∈ τ.S) (hf : FlipPair σ (a i) (a j)) :
    ¬Relates ρ ρ.Re := by
  intro rel
  obtain ⟨z,hz,zi,zj,off⟩ := hf
  have zk := h.lift_shift hz (zi.trans zj.symm) (off _ h.rotate.swap.real
    h.rotate.ne.symm h.swap.rotate.ne.symm)
  have hm := real_of_mem h.family'.clean (h.survived hi)
  apply Bool.false_ne_true
  exact (par_left rel.nd hm (rel.direction zk) (fun l hl ne => by
    have hs := h.family'.clean.normal.realSub _ hl
    have := h.second.trail.subset hs
    exact off _ (real_of_mem h.inst (h.old hs)) ne (fun e =>
      h.ne (h.same.name h.first.sub.inst hi (e ▸ this))))).symm.trans zi

theorem ordinary' (hf : phi11 σ = 22 → FlipPair σ (a i) (a j)) (he : phi11 ρ = 14) :
    ¬Relates ρ ρ.Re := by
  obtain ⟨e,g⟩ := h.prices
  have pair := hf (by unfold bill at *;omega)
  by_cases hi : a i ∈ τ.S
  · exact h.no_relation hi pair
  exact h.flip.no_relation (h.first.one_lost h.fit.inst e (by decide)
    h.middle.noAux (h.reads _ h.left).1 hi (h.reads _ h.right).1 h.ne.symm) pair.symm

end TripleComparison
end KnuthNet
