import KnuthConjecture.Network.JointRead

set_option autoImplicit false

/-! # Excluding a private first pair with all six inputs present -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}
variable {p : Bool}

theorem positive_diagonal {q}
    (det : Determines (pos c) [pair q (last false) F,Q,V,H,J]) : q false false ≠ q true true := by
  intro eq
  have e := det (c,c,false,false,false) (c,c,true,false,false) (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact eq
    all_goals rfl)
  cases c <;> contradiction

theorem private_data (m : Model D s v U (task p c) (names p)) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = last p) (ej : m.label j = F)
    (l : i ∉ refs G o) (r : j ∉ refs G o)
    (mode : p = true ∧ G.length < fee c + 2 ∨ g.conj = false) : False := by
  have pm : (names p).Perm [last p,F,Q,V,H,J] :=
    (List.perm_append_comm (l₁ := [Q,V]) (l₂ := [last p,F])).append_right [H,J]
  rcases mode with ⟨rfl,lt⟩|sum
  · exact Nat.not_le_of_lt lt (ord.both m h ei ej pm l r (negative_data_join c))
  obtain ⟨q,_,op,gate⟩ := ord.binary m h ei ej
  have ne (q' : Bool → Bool → Bool) (det : Determines (task p c) [pair q' (last p) F,Q,V,H,J]) :
      q' false false ≠ q' true true := by
    cases p
    · exact positive_diagonal det
    exact diagonal_ne det
  obtain ⟨hi,hj,neq⟩ := ord.mem h
  have pp := (pm.symm.trans m.perm).trans ((pair_perm hi hj neq).map _)
  rw [List.map_cons,List.map_cons,ei,ej] at pp
  have bad := m.remaining (k := G.length + 1) h ((h.nd.erase i).erase j)
    (fun _ m => List.erase_subset (List.erase_subset m))
    (fun t ht mem => (h.nd.erase i).mem_erase_iff.mpr ⟨fun eq => r (eq ▸ mem),
      h.nd.mem_erase_iff.mpr ⟨fun eq => l (eq ▸ mem),ht⟩⟩) pp.cons_inv.cons_inv gate (fun det =>
        False.elim (ne _ det (by rw [op sum];rfl)))
  omega

theorem all_private (m : Model D s v U (task p c) (names p)) (h : Active D s U (g :: G) v o)
    (only : ∀ i ∈ U, (refs (g :: G) o).count i = 1)
    (len : G.length < if c then 7 else 6)
    (mode : p = true ∧ G.length < fee c + 2 ∨ g.conj = false) : False := by
  obtain ⟨r,er⟩ := (all_symm p c).locate m h.chain.1 h.chain.2.1 (h.different g List.mem_cons_self)
  have tail (i) (hi : i ∈ U) (read : g.reads i) : i ∉ refs G o := by
    intro mem
    have := List.count_pos_iff.mpr mem
    have eq := only i hi
    rw [refs,List.count_cons,List.count_cons] at eq
    rcases read with rfl|rfl <;> simp at eq <;> omega
  have no (i j) (ord : Order g i j) (e : Ends Q V (last p) F (r.label i) (r.label j)) : False := by
    have a := tail i (ord.mem h).1 ord.read.1
    have b := tail j (ord.mem h).2.1 ord.read.2
    rcases e with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact Nat.not_le_of_lt len (ord.both r h x y .rfl a b (two_free p c).join)
    · exact Nat.not_le_of_lt len (ord.both r h x y ((List.Perm.swap _ _ _).cons Q)
        a b (mixed_join p c))
    exact private_data r h ord x y a b mode
  exact er.elim (no _ _ (.inl ⟨rfl,rfl⟩)) (no _ _ (.inr ⟨rfl,rfl⟩))

theorem negative_full (m : Model D s v U (neg c) (names true)) (h : Active D s U G v o) :
    3 + fee c ≤ G.length := by
  cases G with
  | nil =>
    have one := m.perm.length_eq
    rw [List.length_map,show (names true).length = 6 from rfl] at one
    have := nodup_length_le145 _ _ h.nd h.used
    simp [refs] at this
    omega
  | cons g G =>
    apply Nat.le_of_not_gt
    intro small
    apply all_private m h (full_once m h small)
    · cases c <;> simp [fee] at small ⊢ <;> omega
    exact .inl ⟨rfl,by rw [List.length_cons] at small; omega⟩

#print axioms negative_full

end KnuthNet.Restriction.Block
