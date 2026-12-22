import KnuthConjecture.Network.OneRelation
import KnuthConjecture.Network.DataGate

set_option autoImplicit false

/-! # The free signs of a quartet are independent of every other sign -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {i j : Nat} {g : Box}

open TableSearch

open Block

def Outside (a : Nat → Nat) (m : Model σ.Dom (target σ) n.v n.X (task b c) quint) :=
  ∀ i ∈ n.X, m.label i = Q ∨ m.label i = Block.V → ∃ z, Solo σ (a i) z

theorem Frame.quartet (h : Frame σ n a q A V) (r : Read σ n a n.v) (orient : Oriented σ b c)
    (len : A.length = 3) :
    ∃ p, (∃ m : Model σ.Dom (target σ) n.v n.X (task p c) quint, Outside (n := n) a m) ∨
      Nonempty (Model σ.Dom (target σ) n.v n.X (task p c) (names p)) := by
  let L := data ++ [Q,Block.V]
  have order : L.Perm quint := List.perm_append_comm (l₁ := data) (l₂ := [Q,Block.V])
  have lb : (A ++ V).length = σ.Fp.length := by rw [List.length_append,h.card,h.dim]
  obtain ⟨l,hl,e,hs⟩ := dependent (L := L) h.inst h.perm h.rel lb ⟨_,rfl⟩
    (lb.trans (h.dim.trans (show L.length = 5 from rfl).symm)) b
  let p := parityOver (q :: A) (oriented σ b σ.x0)
  rw [len] at e
  have th : (q :: (A ++ V)).map l = Block.last p :: L := by rw [List.map_cons,e,hl];rfl
  have put : (Block.last p :: L).Perm (names p) :=
    (order.cons _).trans (List.perm_middle (l₁ := [Q,Block.V]) (l₂ := data)).symm
  have pm : (names p).Perm (σ.Re.map l) := put.symm.trans (th ▸ (h.perm.map l).symm)
  refine ⟨p,?_⟩
  rcases h.ports with t|t
  · left
    obtain ⟨m,labels⟩ := signed_model (inst11_of_inst37 h.inst) orient l pm
      (R := quint) (order.symm.trans (by rw [← hl];exact (t.map l).symm)) r hs
    refine ⟨m,?_⟩
    intro i hi control
    refine h.rel.outside_solo h.inst (by rw [h.perm.length_eq,List.length_cons,lb])
      (by simp) (r i hi).1 ?_
    intro mem
    have val : (q :: A).map l = Block.last p :: data := by
      have ha : A.map l = data := by
        rw [← List.take_left (l₁ := A) (l₂ := V),List.map_take,hl,len]
        rfl
      rw [List.map_cons,e,ha]
      rfl
    have hd : m.label i ∈ Block.last p :: data := by
      rw [labels,← val]
      exact List.mem_map_of_mem mem
    have eq : m.label i (true,true,false,false,false) = m.label i (false,false,false,false,false) := by
      simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with hd|hd|hd|hd <;> rw [hd] <;> rfl
    rcases control with k|k <;> rw [k] at eq <;> contradiction
  exact .inr (signed (inst11_of_inst37 h.inst) orient l pm
    (put.symm.trans (by rw [← th];exact (t.map l).symm)) r hs)

end KnuthNet.Six
