import KnuthConjecture.Network.NegativeCuts
import KnuthConjecture.Network.BlockPairs

set_option autoImplicit false

/-! # How many times the inputs of a negative quartet can be read -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}

theorem distinct : quint.Nodup := by
  have n (a : Quint → Bool) (x : Quint) (h : a x = true) (R : List (Quint → Bool))
      (e : R.map (fun k => k x) = List.replicate R.length false) : a ∉ R := by
    intro m
    have := List.mem_map_of_mem (f := fun k => k x) m
    rw [e,h] at this
    simp at this
  change [Q,V,F,H,J].Nodup
  exact List.nodup_cons.mpr ⟨n _ (true,false,false,false,false) rfl _ rfl,
    List.nodup_cons.mpr ⟨n _ (false,true,false,false,false) rfl _ rfl,
      List.nodup_cons.mpr ⟨n _ (false,false,true,false,false) rfl _ rfl,
        List.nodup_cons.mpr ⟨n _ (false,false,false,true,false) rfl _ rfl,by simp⟩⟩⟩⟩

theorem distinct_full : (names true).Nodup := by
  have ne : last true ∉ quint := by
    intro m
    have e : quint.map (fun a => a (pure false)) = List.replicate 5 false := rfl
    have := List.mem_map_of_mem (f := fun a => a (pure false)) m
    rw [e,show last true (pure false) = true from rfl] at this
    simp at this
  exact (List.perm_middle (a := last true) (l₁ := [Q,V]) (l₂ := data)).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨ne,distinct⟩)

theorem data_cost (m : Model D s v U (neg c) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) (ei : m.label i ∈ data) (ej : m.label j ∈ data)
    (b : Bool) :
    ∃ r : Model D s v U (neg c) quint, r.label i = F ∧ r.label j = H ∧
      fee c + (refs G o).count i + (refs G o).count j ≤ G.length ∧
      (fee c + (refs G o).count i + (refs G o).count j = G.length → Apart [i,j] G →
        ∀ g ∈ G, g.reads i → ¬∃ p, ∀ x, v (r.row (cancel b x)) g.dst = p) := by
  obtain ⟨r,e,k⟩ := (symm true c).choose m ei ej (fun id => ne (m.injective distinct hi hj id))
  have p : quint.Perm [r.label i,r.label j,Q,V,J] := by
    rw [e,k]
    exact (List.perm_append_comm (l₁ := [Q,V]) (l₂ := [F,H])).append_right [J]
  exact ⟨r,e,k,(remaining c b).two_marks r h.chain h.nd h.sound h.result h.live hi hj ne p
    ⟨b,by rw [e];intros;rfl⟩ ⟨!b,by rw [k];intros;rfl⟩⟩

theorem control_once (m : Model D s v U (neg c) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (ei : m.label i = Q ∨ m.label i = V)
    (small : G.length < 4 + fee c) : (refs G o).count i = 1 := by
  obtain ⟨r,e⟩ := (symm true c).one_control m ei
  exact outside_once r h hi e majority (control_base c true) small

theorem full_control_once (m : Model D s v U (neg c) (names true)) (h : Active D s U G v o)
    (hi : i ∈ U) (ei : m.label i = Q ∨ m.label i = V)
    (small : G.length < 3 + fee c) : (refs G o).count i = 1 := by
  obtain ⟨r,e⟩ := (all_symm true c).one_control m ei
  exact outside_once r h hi e odd_maj (control_extra c true) small

end KnuthNet.Restriction.Block
