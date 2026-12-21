import KnuthConjecture.Network.RowPair

set_option autoImplicit false

/-! # The two costs at a branching pair

An optimal restricted network that still separates its domain cannot
contain a zero group. If read, the group can be fixed for free. If
unread, it can be deleted without changing rank.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q i j p : Nat}
  {r : Row} {b : Bool}

structure BranchRow (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) : Prop extends RowPair σ n a q i j r p where
  branch : 3 ≤ n.d q

namespace RowPair

variable (h : RowPair σ n a q i j r p)
include h

theorem project (b) (hp : 10 < phi11 (side σ a i j p b)) :
    let τ := side σ a i j p b
    ∃ m k f, InputTrace τ.Dom (target τ) (n.turn q r) m [q] f ∧
      m.X = n.X ∧ Fit τ k ∧ k.X = n.X.erase j ∧ k.v = n.v ∧
      Separates τ.Dom k ∧ k.price + 1 + n.d q + bonus f n.G n.o ≤ n.price ∧
      (∀ A, Opt τ.Dom (target τ) A k → ¬Contact m i j) := by
  intro τ
  obtain ⟨m,f,tr,hx,ht,hc⟩ := h.trace b hp
  have hv : m.v = n.v := tr.val
  obtain ⟨k,hr,hi,hk,hl,hn⟩ := ht.run.identify (hx.symm ▸ h.left) (hx.symm ▸ h.right)
    h.ne (by rw [Net.port,Net.port,hv]; exact (h.clash b).symm)
    (varies_large ht.inst hp)
  rw [hx] at hi
  rw [hv] at hk
  refine ⟨m,k,f,tr,hx,⟨ht.inst,hr,?_⟩,hi,hk,?_,by omega,hn⟩
  · intro t hmem
    rw [hi] at hmem
    rw [hk]
    exact (h.fit.sub (h.sub b)).atoms t (List.mem_of_mem_erase hmem)
  intro x hx' y hy' eq
  rw [hi,hk] at eq
  apply h.applies (h.sub b) _ hx' _ hy'
  intro t ht
  by_cases e : t = j
  · subst t
    exact (h.clash b).symm.agree hx' hy' (eq i ((List.mem_erase_of_ne h.ne).mpr h.left))
  exact eq t ((List.mem_erase_of_ne e).mpr ht)

theorem low (b) (hp : 14 < phi11 (side σ a i j p b)) :
    (n.d q : Int) + 1 ≤ cost11 σ (xor11 (a i) (a j)) p b := by
  obtain ⟨_,_,_,_,_,ht,_,_,_,hc,_⟩ := h.project b (by omega)
  have := h.rank b
  have := h.lowerIH.large ht hp (by omega)
  have := h.price
  change _ ≤ phi11 σ - phi11 (side σ a i j p b)
  omega

end RowPair

namespace BranchRow

open RowPair

variable (h : BranchRow σ n a q i j r p)
include h

theorem low (b) : 4 ≤ cost11 σ (xor11 (a i) (a j)) p b := by
  have := h.big
  have := h.branch
  by_cases hp : 14 < phi11 (side σ a i j p b)
  · have := h.toRowPair.low b hp
    omega
  change _ ≤ phi11 σ - phi11 (side σ a i j p b)
  omega

theorem four (hc : cost11 σ (xor11 (a i) (a j)) p b ≤ 4) :
    n.d q = 3 ∧ Inst37 (side σ a i j p b) ∧
      ∃ m k f, InputTrace (side σ a i j p b).Dom (target (side σ a i j p b))
        (n.turn q r) m [q] f ∧ m.X = n.X ∧ Fit (side σ a i j p b) k ∧
        k.X = n.X.erase j ∧ k.v = n.v ∧ k.price + 4 = n.price ∧ bonus f n.G n.o = 0 ∧
        ¬Contact m i j := by
  have := h.big
  have := h.branch
  have := h.price
  have := h.rank b
  change phi11 σ - phi11 (side σ a i j p b) ≤ 4 at hc
  obtain ⟨m,k,f,tr,hx,ht,hi,hv,hs,hh,hn⟩ := h.project b (by omega)
  obtain ⟨_,ho⟩ := h.paid ht (by omega) (by omega) (by omega)
  exact ⟨by omega,h.lowerIH.clean_of_separates ht (by omega) (by omega) (by omega) hs,
    m,k,f,tr,hx,ht,hi,hv,by omega,by omega,hn _ ho⟩

theorem alternatives :
    (∃ b, cost11 σ (xor11 (a i) (a j)) p b = 4) ∨
    (∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn b
  have hl (d) := h.low d
  have hv (d) : 6 ≤ cost11 σ (xor11 (a i) (a j)) p d := by
    have := hl d
    have := cost_even11 σ (xor11 (a i) (a j)) p d
    have ne : cost11 σ (xor11 (a i) (a j)) p d ≠ 4 := fun he => hn ⟨d,he⟩
    omega
  have := hv b
  have := hv (!b)
  have := cost_avg11 h.fit.inst (xor11 (a i) (a j)) h.pivot b
  omega

end BranchRow

#print axioms BranchRow.four
#print axioms BranchRow.alternatives

end KnuthNet
