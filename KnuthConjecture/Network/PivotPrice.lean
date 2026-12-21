import KnuthConjecture.Network.PaidPair

set_option autoImplicit false

/-! # Exact prices before dropping unused variables at a pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {D : Domain} {s : Sig} {i j q k : Nat} {r : Row}
    {σ τ : State145} {a : Nat → Nat} {l : Sig}

theorem PivotRow.clear (h : PivotRow n q r) (hr : Runs D s n) (hb : Basic n)
    (hf : Fixed D (n.port q)) :
    ∃ S P, Move D n.v n.X n.Y n.R n.P n.X (n.Y.erase q) S P ∧
      Solvent (n.Y.erase q) S P ∧
      cost n.X (n.Y.erase q) S P + (r.length - 2) + (n.d q - r.count q) = n.linearCost ∧
      ∀ i ∈ n.X, (S.flatten ++ P).count i + r.count i = n.d i := by
  have hp := List.perm_cons_erase h.row
  have hs := (Simplifies.refl hr.lin hr.holds).perm hp
  obtain ⟨hl,sol,fee⟩ := hs.lin.direct (hb.normal.perm hp) h.aux h.minor
  have ht : Holds D n.v (n.R.erase r) := hr.holds.subset fun _ he => List.mem_of_mem_erase he
  refine ⟨_,_,⟨hl,ht.fix hf,fun _ e => e,fun _ e => List.mem_of_mem_erase e,
    Routes.fix hf _⟩,sol,?_,?_⟩
  · have eq : n.linearCost = cost n.X n.Y (r :: n.R.erase r) n.P :=
      charge_perm (hp.flatten.append_right n.P)
    rw [eq,Net.d,Net.L,(hp.flatten.append_right n.P).count_eq,List.flatten_cons,
      List.append_assoc,List.count_append,Nat.add_sub_cancel_left]
    exact fee
  intro i hi
  have ne := hr.lin.sep hi h.aux
  rw [flat_filter_names,← List.filter_append,count_filter_keep (by simpa using ne),
    Net.d,Net.L,(hp.flatten.append_right n.P).count_eq,List.flatten_cons,List.append_assoc,
    Nat.add_comm,← List.count_append]

/-- Every surviving pair of real directions that has been identified
    forces a zero group on any face costing at least six. -/
theorem collision_zero (hi : Inst37 σ) (ht : Inst11 τ) (hd : τ.Fp.length + 1 = σ.Fp.length)
    (hr : τ.S ⊆ σ.Re) (hc : 6 ≤ bill σ τ)
    {u v : Nat} (hu : u ∈ σ.Re) (hv : v ∈ σ.Re) (hn : u ≠ v)
    (he : Same τ.Dom (coord u) (coord v)) : ∃ t ∈ τ.S, t ∉ τ.Re := by
  apply Classical.byContradiction
  intro h
  have h0 : aux145 τ = 0 := Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ ht.pre.Snodup
    (fun t hg => Classical.byContradiction (fun e => h ⟨t,hg,e⟩)))
  have hb := nodup_length_le145 _ _ ht.pre.Renodup ht.pre.realSub
  rw [bill,phi11,phi11,h0,hi.noAux] at hc
  have rev := mem_of_length145 _ _ ht.pre.Snodup (fun _ e => hr e) (by omega)
  exact hn (he.name ht (rev _ hu) (rev _ hv))

#print axioms PivotRow.clear
#print axioms collision_zero

end KnuthNet
