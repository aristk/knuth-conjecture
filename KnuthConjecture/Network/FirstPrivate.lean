import KnuthConjecture.Network.BothPrivate

set_option autoImplicit false

/-! # A repeated data bit in a cheaper circuit -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}

theorem mixed_rows (c) : Rows (neg c) Q F [V,H,J] := by
  intro q det
  have eq {a b d e : Bool} (k : q a b = q d e) (v y z : Bool) :
      neg c (a,v,b,y,z) = neg c (d,v,e,y,z) := by
    apply det
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact k
    all_goals rfl
  rcases three_values (fun p : Bool × Bool => q p.1 p.2)
    (false,false) (false,true) (true,false) with k|k|k
  · have := eq k c false true
    cases c <;> contradiction
  all_goals have := eq k true false false; cases c <;> contradiction

theorem data_rows (c) : Rows (neg c) F H [Q,V,J] := by
  intro q det
  have eq {a b d e : Bool} (k : q a b = q d e) (z : Bool) :
      neg c (true,true,a,b,z) = neg c (true,true,d,e,z) := by
    apply det
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact k
    all_goals rfl
  rcases three_values (fun p : Bool × Bool => q p.1 p.2)
    (false,false) (false,true) (true,true) with k|k|k
  · have := eq k true
    cases c <;> contradiction
  all_goals have := eq k false; cases c <;> contradiction

theorem some_repeated (m : Model D s v U (neg c) quint) (h : Active D s U (g :: G) v o) :
    ∃ i ∈ U, 2 ≤ (refs (g :: G) o).count i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,er⟩ := (symm true c).locate m h.chain.1 h.chain.2.1 (h.different g List.mem_cons_self)
  have tail (i) (hi : i ∈ U) (read : g.reads i) : i ∉ refs G o := by
    intro mem
    have := List.count_pos_iff.mpr mem
    apply no
    refine ⟨_,hi,?_⟩
    rw [refs,List.count_cons,List.count_cons]
    rcases read with rfl|rfl <;> simp <;> omega
  have bad (i j) (ord : Order g i j) (e : Ends Q V F H (r.label i) (r.label j)) : False := by
    have l := tail i (ord.mem h).1 ord.read.1
    have k := tail j (ord.mem h).2.1 ord.read.2
    apply Nat.not_succ_le_self G.length
    rcases e with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact ord.both r h x y .rfl l k (negative_rows c).join
    · exact ord.both r h x y ((List.Perm.swap _ _ _).cons Q) l k (mixed_rows c).join
    exact ord.both r h x y
      ((List.perm_append_comm (l₁ := [Q,V]) (l₂ := [F,H])).append_right [J]) l k (data_rows c).join
  exact er.elim (bad _ _ (.inl ⟨rfl,rfl⟩)) (bad _ _ (.inr ⟨rfl,rfl⟩))

end KnuthNet.Restriction.Block
