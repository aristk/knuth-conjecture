import KnuthConjecture.Network.Restrictions
import KnuthConjecture.Network.SixReduction

set_option autoImplicit false

/-! # Passing a small ordinary lower bound to networks

Optimize over the allowed input signals first. Essentiality keeps
each of them, so the resulting surplus is small enough to unfold
the affine equations without increasing the gate count.
-/

namespace KnuthNet.Restriction

open KnuthMatrix

variable {α : Type} {D : Domain} {s : Sig} {v : Values} {U : List Nat}
  {f : α → Bool} {L : List (α → Bool)} {n : Net} {d : Nat}

theorem Lower.network (h : Lower f L d) (he : Essential f L) (size : 2 ≤ U.length)
    (small : d ≤ U.length + 3) (nd : U.Nodup) (m : Model D s v U f L)
    (run : Runs D s n) (source : ∀ i ∈ n.X, ∃ j ∈ U, Same D (n.port i) (wire v j)) :
    d + U.length ≤ n.price := by
  let A (t : Sig) := ∃ j ∈ U, t = wire v j
  have src : Sources D A n := by
    constructor
    intro i hi
    obtain ⟨j,hj,hs⟩ := source _ hi
    exact ⟨_,⟨j,hj,rfl⟩,hs⟩
  obtain ⟨k,opt⟩ := best_exists run src
  have nc := m.varies h.changes
  have ex (i) : ∃ j, i ∈ k.X → j ∈ U ∧ Same D (k.port i) (wire v j) := by
    by_cases hm : i ∈ k.X
    · obtain ⟨_,⟨j,hj,rfl⟩,hs⟩ := opt.src.input _ hm
      exact ⟨j,fun _ => ⟨hj,hs⟩⟩
    exact ⟨0,fun e => (hm e).elim⟩
  let a i := Classical.choose (ex i)
  have read (i) (hi : i ∈ k.X) : a i ∈ U ∧ Same D (k.port i) (wire v (a i)) :=
    Classical.choose_spec (ex i) hi
  have inj := nodup_map_on_gen145 a _ opt.run.lin.inputs (by
    intro i hi j hj eq
    apply opt.distinct nc i hi j hj
    have := (read i hi).2
    rw [eq] at this
    exact this.trans (read j hj).2.symm)
  have sub : k.X.map a ⊆ U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (read _ hi).1
  have all : U ⊆ k.X.map a := by
    intro j hj
    apply Classical.byContradiction
    intro missing
    apply he _ _ (m.perm.trans ((List.perm_cons_erase hj).map _))
    intro x y same
    have ans := opt.run.agree (m.valid x) (m.valid y) (by
      intro i hi
      obtain ⟨mem,hs⟩ := read i hi
      have hm : a i ∈ U.erase j := nd.mem_erase_iff.mpr ⟨fun e => missing (e ▸ List.mem_map_of_mem hi),mem⟩
      obtain ⟨p,hp⟩ := m.read _ mem
      apply hs.agree (m.valid x) (m.valid y)
      simp [wire,hp,same _ (List.mem_map_of_mem hm)])
    obtain ⟨p,hp⟩ := m.out
    rw [hp,hp] at ans
    simpa using ans
  have perm := perm_of_nodup_subset145 _ _ nd all (nodup_length_le145 _ _ inj sub)
  have len : U.length = k.X.length := by simpa using perm.length_eq
  have fee := opt.low n run src
  apply Nat.le_of_not_gt
  intro cheap
  unfold Net.price at fee cheap
  obtain ⟨g,G,w,o,act,eq,hv⟩ := opt.toOpt.active (opt.basic nc) nc
    (by unfold Net.surplus;omega) (by omega)
  have hm : Model D s w k.X f L := by
    refine ⟨m.row,m.valid,m.label ∘ a,?_,?_,m.out⟩
    · simpa only [List.map_map] using m.perm.trans (perm.map m.label)
    intro i hi
    obtain ⟨mem,hs⟩ := read _ hi
    obtain ⟨p,hp⟩ := m.read _ mem
    obtain ⟨q,hq⟩ := hs.phase
    refine ⟨xor q p,fun x => ?_⟩
    change wire w i _ = _
    rw [hv i hi,hq _ (m.valid x)]
    simp [wire,hp]
  have := h.cost act.chain act.sound act.result act.nd hm
  omega

#print axioms Lower.network

end KnuthNet.Restriction
