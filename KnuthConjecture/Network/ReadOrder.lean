import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # Counting simultaneous readers in an ordinary circuit -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {G H : Program} {o i j : Nat} {g u t : Box}

theorem refs_perm (h : G.Perm H) (o : Nat) : (refs G o).Perm (refs H o) := by
  have eq (J : Program) : (J.map fun r => [r.a,r.b]).flatten ++ [o] = refs J o := by
    induction J <;> simp_all [refs]
  rw [← eq,← eq]
  exact ((h.map _).flatten).append_right _

theorem count_without (hg : g ∈ G) (rd : g.reads i) :
    (refs (G.erase g) o).count i + 1 ≤ (refs G o).count i := by
  rw [(refs_perm (List.perm_cons_erase hg) o).count_eq,refs,List.count_cons,List.count_cons]
  rcases rd with rfl|rfl <;> simp <;> omega

theorem two_only (hg : g ∈ G) (rd : g.reads i) (cnt : (refs G o).count i ≤ 2)
    (hu : u ∈ G) (ru : u.reads i) (ne : u ≠ g)
    (ht : t ∈ G) (rt : t.reads i) (nt : t ≠ g) : t = u := by
  have work := count_without (o := o) hg rd
  have mu := (List.mem_erase_of_ne ne).mpr hu
  have use := List.count_pos_iff.mpr (ru.mem (box_refs mu o).1 (box_refs mu o).2)
  exact (sole_of_count mu ru (o := o) (by omega)).only _ ((List.mem_erase_of_ne nt).mpr ht) rt

end KnuthNet
