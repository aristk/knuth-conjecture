import KnuthConjecture.Network.EvenFinish

set_option autoImplicit false

/-! # Equality on six bits subject to one parity costs seven gates -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {D : Domain} {x y : Bits} {v : Values} {G : Program} {U : List Nat}
    {o : Nat} {s f : Sig}

theorem Corners.even (h : Corners D s v U x y f) (p : Even f)
    (ch : Chain U G o) (nd : U.Nodup) (live : Live G o) (snd : Sound D v G)
    (ans : Same D s (wire v o)) (dim : U.length = 6) : 7 ≤ G.length := by
  apply Nat.le_of_not_gt
  intro small
  have off : moves x y v o = false := by
    have := ans.symm.agree h.left h.right h.accepts.symm
    unfold wire at this
    simp [moves,this]
  have atOutput : o ∈ ids G := by
    rcases List.mem_append.mp (ch.cover _ (answer_ref _ _)) with m|m
    · exact (Bool.false_ne_true (off.symm.trans (h.change o m))).elim
    exact m
  have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨atOutput,by simp [off]⟩ :
    o ∈ (ids G).filter (fun i => !moves x y v i))
  have count := (List.filter_append_perm (moves x y v) (ids G)).length_eq
  rw [List.length_append,show (ids G).length = G.length from List.length_map _] at count
  obtain ⟨C,ev,l,_,t,su⟩ := system ch nd live snd h.left h.right
  apply Bad.impossible
  refine ⟨(ch.names nd).filter _,su,p,h.rigid ch ans ev,?_,by omega⟩
  rw [List.filter_append,List.length_append,List.filter_eq_self.mpr h.change]
  omega

#print axioms Corners.even

end KnuthNet.Agreement
