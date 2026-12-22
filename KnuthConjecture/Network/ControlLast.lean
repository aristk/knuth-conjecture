import KnuthConjecture.Network.ControlOrder

set_option autoImplicit false

/-! # Only one possible final XOR -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

open Degree

variable {m : Panel D s v U} {H J : Program} {T : Box} {k : Nat}

theorem Read.early (r : Read m (H ++ g :: J) o i g j) (hk : k ∈ U ++ ids H) :
    whole m (wire v k) = false :=
  (whole_test m).program (whole_parity m) (initial r.chain hk)
    (fun _ e => (r.sound _ (List.mem_append_left _ e)).restrict (sub m))
    (Same.refl _ _) (by rw [r.before.1];decide)

theorem Read.not_last (r : Read m G o i g j) : g.dst ≠ o := by
  obtain ⟨a,b,d,_,eq⟩ := r.point
  intro e
  have same (t u : Trio) : s (m.row (a,t)) = s (m.row (a,u)) := by
    apply r.result.agree (m.valid _) (m.valid _)
    simp [wire,← e,eq]
  obtain ⟨p,hp⟩ := m.out
  have h := same (solid false) (true,false,false)
  rw [hp,hp] at h
  have := Bool.xor_right_inj.mp h
  cases a <;> contradiction

theorem Read.last (r : Read m (H ++ g :: J) o i g j) :
    ∃ k ∈ U ++ ids H, changing m g.dst = true ∧ changing m k = true ∧
      Same D s (fun x => xor (v x g.dst) (v x k)) := by
  have divide (k) (hk : k ∈ U ++ ids (H ++ g :: J)) :
      k ∈ U ++ ids H ∨ k = g.dst ∨ k ∈ ids J := by
    simp only [ids,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at hk ⊢
    exact hk.elim (fun h => .inl (.inl h))
      (fun h => h.elim (fun h => .inl (.inr h)) .inr)
  have no : o ∉ U ++ ids H := by
    intro e
    have d := (whole_test m).program (whole_parity m) (initial r.chain e)
      (fun _ w => (r.sound _ (List.mem_append_left _ w)).restrict (sub m))
      (r.result.restrict (sub m)) (by rw [r.before.1];decide)
    exact Bool.false_ne_true (d.symm.trans (top m))
  have rest (t) (ht : t ∈ J) : t ∈ H ++ g :: J :=
    List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  obtain ⟨t,mt,out⟩ := mem_ids.mp (((divide _ r.chain.answer).resolve_left no).resolve_left
    r.not_last.symm)
  have hc := r.before.2 t mt
  have op := r.sound _ (rest t mt)
  rw [Box.ok,Op,hc,ite_eq_right Bool.false_ne_true,out] at op
  have ans : Same D s (fun x => xor (v x t.a) (v x t.b)) := r.result.trans op
  have both : changing m t.a = true ∧ changing m t.b = true := by
    have := r.count.2 _ (rest t mt) hc
    exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this).1).2,
      (Bool.and_eq_true_iff.mp this).2⟩
  have before (k) (hk : k ∈ refs (H ++ g :: J) o) (move : changing m k = true) :
      k ∈ U ++ ids H ∨ k = g.dst := by
    rcases divide _ (r.chain.cover _ hk) with ha|ha|ha
    · exact .inl ha
    · exact .inr ha
    obtain ⟨u,mu,rfl⟩ := mem_ids.mp ha
    exact (Bool.false_ne_true ((r.still (rest _ mu) (r.before.2 _ mu)).symm.trans move)).elim
  obtain ⟨ha,hb⟩ := box_refs (rest _ mt) o
  rcases before _ ha both.1 with a|a <;> rcases before _ hb both.2 with b|b
  · have par := whole_parity m
    have total := par.add (wire v t.a) (wire v t.b)
    rw [r.early a,r.early b,Bool.xor_self] at total
    have eq := par.flip ((whole_test m) [] (List.nil_subset _) (by decide))
      (ans.restrict (sub m))
    simp only [monomial,List.all_nil,Bool.and_true] at eq
    exact (Bool.false_ne_true (total.symm.trans (eq.symm.trans (top m)))).elim
  · refine ⟨t.a,a,b ▸ both.2,both.1,ans.trans (Same.of_eq ?_)⟩
    intro x _
    rw [b,Bool.xor_comm]
  · exact ⟨t.b,b,a ▸ both.1,both.2,by rw [← a];exact ans⟩
  exact (r.different _ (rest _ mt) (a.trans b.symm)).elim

#print axioms Read.last

end KnuthNet.Restriction.Control
