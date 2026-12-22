import KnuthConjecture.Network.MajorityRead

set_option autoImplicit false

/-! # Three ANDs cannot realize the required majority slice -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

open Block TableSearch

variable {D : Domain} {s : Sig} {n : Net} {i j k : Nat} {N M T g : Box}
    {r : Model D s n.v n.X (Block.neg false) quint}

variable (h : Setup n r i N)
include h

theorem Setup.last : ∃ L T, n.G = L ++ [T] ∧ T.dst = n.o ∧ T.conj = true := by
  have nc : n.G.reverse ≠ [] := by
    intro he
    have := h.count
    rw [List.reverse_eq_nil_iff.mp he] at this
    contradiction
  obtain ⟨T,P,e⟩ := List.exists_cons_of_ne_nil nc
  have eq : n.G = P.reverse ++ [T] := by simpa using congrArg List.reverse e
  have live := h.act.live
  have ch := h.act.chain
  rw [eq] at live ch
  obtain ⟨ans,no⟩ := ch.last live
  refine ⟨_,_,eq,ans,?_⟩
  cases ex : T.conj with
  | true => rfl
  | false =>
    have ht : T ∈ n.G := by rw [eq];simp
    obtain ⟨t,mt,_,rd⟩ := (h.layout _ ht ex).2
    exact (no t (eq ▸ mt) rd).elim

theorem Setup.impossible : False := by
  obtain ⟨L,T,eq,ans,hand⟩ := h.last
  have ht : T ∈ n.G := by rw [eq];simp
  have ne := h.final_ne ht hand ans
  have lo : N ∈ L := by
    have gate := h.gate
    rw [eq] at gate
    exact (List.mem_append.mp gate).resolve_right (fun k => ne (List.mem_singleton.mp k).symm)
  have size := h.count
  rw [eq,List.filter_append,List.length_append] at size
  have cnt : (L.filter Box.conj).length = 2 := by simp [hand] at size;omega
  have nd := h.distinct
  rw [eq] at nd
  have uniq : (L.filter Box.conj).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_append.mp nd).1
  have mn : N ∈ L.filter Box.conj := List.mem_filter.mpr ⟨lo,h.hand⟩
  obtain ⟨M,rem⟩ := List.length_eq_one_iff.mp (show ((L.filter Box.conj).erase N).length = 1 by
    rw [List.length_erase_of_mem mn,cnt])
  have mh : M ∈ (L.filter Box.conj).erase N := by rw [rem];simp
  obtain ⟨diff,ma⟩ := uniq.mem_erase_iff.mp mh
  obtain ⟨mem,am⟩ := List.mem_filter.mp ma
  have ands (g) (hg : g ∈ L) (hg' : g.conj = true) : g = N ∨ g = M := by
    by_cases e : g = N
    · exact .inl e
    have he := uniq.mem_erase_iff.mpr ⟨e,List.mem_filter.mpr ⟨hg,hg'⟩⟩
    rw [rem] at he
    exact .inr (List.mem_singleton.mp he)
  obtain ⟨b,dn⟩ := h.direct
  have top := h.output ht hand ans
  have l := h.above eq ands ne (.inl rfl)
  have right := h.above eq ands ne (.inr rfl)
  obtain ⟨j,rd,short⟩ := h.short eq ands mem ans (top.moves dn l right)
  have near : Near (value r M.dst) := by
    rcases rd with rfl|rfl
    · exact top.final dn right short
    exact top.swap.final dn l short
  have hm : M ∈ n.G := by rw [eq];exact List.mem_append_left _ mem
  exact (h.and_gate hm am).middle dn (h.below eq ands mem diff (.inl rfl))
    (h.below eq ands mem diff (.inr rfl)) near

#print axioms Setup.impossible

end KnuthNet.Restriction.Majority
