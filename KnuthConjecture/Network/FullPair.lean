import KnuthConjecture.Network.NegativeReads
import KnuthConjecture.Network.QuartetFirst

set_option autoImplicit false

/-! # Canceling two of four available signs -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}

def cancelLast (b : Bool) (x : Trio) : Quint := (!X x,!Y x,!b,Z x,Z x)

theorem last_canceled (b x) : last true (cancelLast b x) = b := by
  simp [last,product,data,F,H,J,A,B,C,X,Y,Z,cancelLast]

theorem two_left (c b) :
    Lower (neg c ∘ cancelLast b) (pull (cancelLast b) [Q,V,H,J]) (fee c) := by
  have eq : neg c ∘ cancelLast b = neg c ∘ cancel b := by
    funext x
    cases b <;> simp [cancelLast,cancel,formula,major]
  rw [eq]
  apply Lower.perm ((remaining c b).duplicate (a := J ∘ cancel b) (by simp [pull]))
  exact (List.perm_middle (a := J ∘ cancel b) (l₁ := [Q ∘ cancel b,V ∘ cancel b])
    (l₂ := [J ∘ cancel b])).symm

theorem full_data_once (m : Model D s v U (neg c) (names true)) (h : Active D s U G v o)
    (hi : i ∈ U) (ei : m.label i ∈ last true :: data)
    (small : G.length < 3 + fee c) : (refs G o).count i = 1 := by
  have pair (x) (hx : x ∈ last true :: data) (ne : m.label i ≠ x) :
      (refs G o).count i = 1 := by
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (m.perm.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    subst x
    obtain ⟨r,l,k⟩ := (all_symm true c).choose m ei hx ne
    have pm : (names true).Perm [r.label i,r.label j,Q,V,H,J] := by
      rw [l,k]
      exact (List.perm_append_comm (l₁ := [Q,V]) (l₂ := [last true,F])).append_right [H,J]
    have cost := ((two_left c false).two_marks r h.chain h.nd h.sound h.result h.live hi hj
      (fun z => ne (by rw [z])) pm ⟨false,by rw [l];exact last_canceled false⟩
      ⟨true,by rw [k];intros;rfl⟩).1
    have := List.count_pos_iff.mpr (h.used _ hi)
    have := List.count_pos_iff.mpr (h.used _ hj)
    omega
  by_cases e : m.label i = last true
  · apply pair F (by simp [data])
    rw [e]
    exact fun eq => Bool.false_ne_true (congrFun eq (pure false)).symm
  exact pair _ List.mem_cons_self e

theorem full_once (m : Model D s v U (neg c) (names true)) (h : Active D s U G v o)
    (small : G.length < 3 + fee c) (i) (hi : i ∈ U) : (refs G o).count i = 1 := by
  have mem := m.perm.mem_iff.mpr (List.mem_map_of_mem hi)
  rcases List.mem_cons.mp mem with e|mem
  · exact full_control_once m h hi (.inl e) small
  rcases List.mem_cons.mp mem with e|mem
  · exact full_control_once m h hi (.inr e) small
  exact full_data_once m h hi mem small

end KnuthNet.Restriction.Block
