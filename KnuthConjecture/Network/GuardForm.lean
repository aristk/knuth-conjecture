import KnuthConjecture.Network.Grouping

set_option autoImplicit false

/-! # The one parity condition imposed by a blocked gate -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {W U : List Nat} {rep : Nat → Nat} {w : Bits} {l : Sig}

/-- Either all translates are allowed, or the blocking equation is
the parity of at least three fixed signs, up to merged pairs. -/
def GuardForm (σ τ : State145) (W : List Nat) (l : Sig) :=
  l = (fun _ => false) ∨ ∃ A : List Nat, A.Nodup ∧ A ⊆ W ∧ 3 ≤ A.length ∧
    ∀ z, Shift σ z → Coherent σ τ z → l z = parityOver A z

def Guarded (σ τ : State145) (W : List Nat) (l : Sig) :=
  GuardForm σ τ W l ∧ DistinctOn (fun z => Shift σ z ∧ l z = false) W

theorem Guarded.none (hi : Inst37 σ) (hf : Frozen σ τ W) : Guarded σ τ W (fun _ => false) := by
  refine ⟨.inl rfl,?_,?_⟩
  · intro i he
    obtain ⟨z,hz,ho⟩ := (Coordinates.real hi).nz i (hf.sub he)
    exact ⟨z,⟨hz,rfl⟩,ho⟩
  intro i he j hj ne
  obtain ⟨z,hz,ho⟩ := (Coordinates.real hi).sep i (hf.sub he) j (hf.sub hj) ne
  exact ⟨z,⟨hz,rfl⟩,ho⟩

theorem third_of_large (nd : W.Nodup) (hs : 3 ≤ W.length) (i j : Nat) :
    ∃ k ∈ W, k ≠ i ∧ k ≠ j := by
  apply Classical.byContradiction
  intro hn
  have := nodup_length_le145 W [i,j] nd fun k hk => by
    by_cases ne : k = i
    · simp [ne]
    by_cases ne' : k = j
    · simp [ne']
    exact (hn ⟨k,hk,ne,ne'⟩).elim
  simp at this
  omega

theorem missing_pair {D : Domain} (hd : ¬DistinctOn D W)
    (nd : W.Nodup) (hs : 3 ≤ W.length) :
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ ∀ z, D z → z j = false → z i = false := by
  apply Classical.byContradiction
  intro none
  have get (i) (hi : i ∈ W) (j) (hj : j ∈ W) (ne : i ≠ j) :
      ∃ z, D z ∧ z i = true ∧ z j = false := by
    apply Classical.byContradiction
    intro no
    exact none ⟨i,hi,j,hj,ne,fun z hz e => Bool.eq_false_iff.mpr fun f => no ⟨z,hz,f,e⟩⟩
  apply hd
  constructor
  · intro i hi
    obtain ⟨j,hj,ne,_⟩ := third_of_large nd hs i i
    obtain ⟨z,hz,ho,_⟩ := get i hi j hj ne.symm
    exact ⟨z,hz,ho⟩
  intro i hi j hj ne
  obtain ⟨z,hz,ho,hf⟩ := get i hi j hj ne
  exact ⟨z,hz,by simp [ho,hf]⟩

theorem par_left (nd : W.Nodup) (hi : i ∈ W)
    (he : parityOver W z = false) (hz : ∀ j ∈ W, j ≠ i → z j = false) : z i = false := by
  rw [par_perm (List.perm_cons_erase hi)] at he
  change xor (z i) (parityOver (W.erase i) z) = false at he
  rw [par_zero (fun j hj => hz _ (List.mem_of_mem_erase hj)
    ((List.Nodup.mem_erase_iff nd).mp hj).1),Bool.xor_false] at he
  exact he

theorem GuardForm.fewer (h : GuardForm σ τ W l) (hl : BoolLinearForm l)
    (nd : W.Nodup) (hs : 3 ≤ W.length) (bad : ¬DistinctOn (Changes σ τ l) W) :
    ∃ L : List Sig, L.length + 1 = W.length ∧ (∀ r ∈ L, BoolLinearForm r) ∧
      (∀ z, (∀ r ∈ L, r z = false) → l z = false) ∧
      ∀ z, Changes σ τ l z → (∀ r ∈ L, r z = false) → ∀ i ∈ W, z i = false := by
  obtain ⟨i,hi,j,hj,ne,f⟩ := missing_pair bad nd hs
  have hj' := (List.mem_erase_of_ne ne.symm).mpr hj
  rcases h with rfl | ⟨A,na,aw,ha,eq⟩
  · refine ⟨(W.erase i).map coord,by rw [List.length_map,List.length_erase_of_mem hi];omega,
      ?_,fun _ _ => rfl,?_⟩
    · intro r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact coordinateEvaluation_boolLinear _
    intro z hz h0 k hk
    by_cases e : k = i
    · exact e ▸ f z hz (h0 _ (List.mem_map_of_mem hj'))
    exact h0 _ (List.mem_map_of_mem ((List.mem_erase_of_ne e).mpr hk))
  obtain ⟨k,hk,ki,kj⟩ := third_of_large na ha i j
  have hk' := (List.mem_erase_of_ne ki).mpr (aw hk)
  refine ⟨l :: ((W.erase i).erase k).map coord,?_,?_,fun _ h0 => h0 _ List.mem_cons_self,?_⟩
  · rw [List.length_cons,List.length_map,List.length_erase_of_mem hk',List.length_erase_of_mem hi]
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact coordinateEvaluation_boolLinear _
  intro z hz h0
  have rest (u) (hu : u ∈ W) (ui : u ≠ i) (uk : u ≠ k) : z u = false :=
    h0 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
      ((List.mem_erase_of_ne uk).mpr ((List.mem_erase_of_ne ui).mpr hu))))
  have other (u) (hu : u ∈ W) (ne' : u ≠ k) : z u = false := by
    by_cases e : u = i
    · exact e ▸ f z hz (rest j hj ne.symm kj.symm)
    exact rest u hu e ne'
  intro u hu
  by_cases e : u = k
  · exact e ▸ par_left na hk ((eq _ hz.1 hz.2.2).symm.trans hz.2.1)
      (fun a ha => other _ (aw ha))
  exact other u hu e

end KnuthChart
