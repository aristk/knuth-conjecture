import KnuthConjecture.Small.KnuthMenuLemmas

set_option autoImplicit false
namespace KnuthBlockedReaders
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts
open L4R4ConeANDResidualClosed L4ParityReadOnce

/-- A private gate and its unique reader cannot share an operand in a
length-minimal circuit. No assumption on the computed function is needed. -/
theorem private_reader_no_shared_input {f : (Nat → Bool) → Bool} {c : Circuit}
    (hmin : LengthMinimalFor f c) {g t i : Nat}
    (ht : t < c.length) (hdeg : gateOutDeg c g = 1)
    (hgt : refsGateB (c.getD t GATE_DEFAULT) g = true)
    (hgi : refsInpB (c.getD g GATE_DEFAULT) i = true) :
    refsInpB (c.getD t GATE_DEFAULT) i = false := by
  apply Bool.eq_false_iff.mpr
  intro hti
  have hgt' : gateReads c t (.gate g) := by simpa [gateReads, refsGateB] using hgt
  have hgi' : (c.getD g GATE_DEFAULT).lhs = .inp i ∨
      (c.getD g GATE_DEFAULT).rhs = .inp i := by simpa [refsInpB] using hgi
  have hti' : (c.getD t GATE_DEFAULT).lhs = .inp i ∨
      (c.getD t GATE_DEFAULT).rhs = .inp i := by simpa [refsInpB] using hti
  have hlt : g < t := lt_of_gateReads_gate c hmin.wf ht hgt'
  have htop : ((c.getD t GATE_DEFAULT).lhs = .gate g ∧
        (c.getD t GATE_DEFAULT).rhs = .inp i) ∨
      ((c.getD t GATE_DEFAULT).lhs = .inp i ∧
        (c.getD t GATE_DEFAULT).rhs = .gate g) := by
    rcases hgt' with hl | hr <;> rcases hti' with hi | hi
    · rw [hl] at hi; cases hi
    · exact Or.inl ⟨hl, hi⟩
    · exact Or.inr ⟨hi, hr⟩
    · rw [hr] at hi; cases hi
  have honly : ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) g = true → q = t := by
    intro q hq hqr
    exact gate_reader_unique_of_outDeg_one c g q t hdeg hq ht
      (by simpa [gateReads, refsGateB] using hqr) hgt'
  rcases hgi' with hl | hr
  · exact triangle_impossible hmin ht hlt honly htop (Or.inl ⟨hl, rfl⟩)
  · exact triangle_impossible hmin ht hlt honly htop (Or.inr ⟨rfl, hr⟩)

/-- All readers of a fixed input, together with all readers of a gate
blocked by that fixation, can be deleted simultaneously. -/
theorem blocked_union_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q ∈ inpReaders c m ∨ q ∈ gateReaders c g)
    (hlen : fixThr (m + 1) r bb ≤ S.length) : MenuWitness (m + 1) r c := by
  have hconst := blocked_const hwf g hg a b cc hfn
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf' := WFFrom_fixInput 0 m bb c hwf
  have hread : gateReaders (fixInput m bb c) g = gateReaders c g :=
    gateReaders_map c g _ (fun gd => refsGateB_fixInputGate m bb gd g)
  refine fix_degen_witness hm hwf hcomp bb S hnd (fun q hq => ?_) hlen
  rcases hS q hq with hi | ht
  · obtain ⟨hql, href⟩ := mem_inpReaders hi
    exact ⟨hql, fixInput_degenAllX m bb c hwf q hql href⟩
  · have hmem : q ∈ g :: gateReaders (fixInput m bb c) g := by
      rw [hread]; exact List.mem_cons_of_mem _ ht
    obtain ⟨hql, hd⟩ := cone_degen hwf' g (by simpa using hg) cc hconst q hmem
    exact ⟨by simpa using hql, hd⟩

/-- A blocked reader of an input read at least twice gives three deletions.
The only possible overlap when the blocked gate is private is a triangle,
which contradicts minimality. -/
theorem blocked_two_readers_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hinput : 2 ≤ inpOutDeg c m)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (hthr : fixThr (m + 1) r bb ≤ 3) : MenuWitness (m + 1) r c := by
  by_cases hbranch : 2 ≤ gateOutDeg c g
  · exact blocked_witness hm hmin.wf hmin.computes g hg a b cc hfn bb hbb (by omega)
  have hlast : g + 1 ≠ c.length := by
    intro he
    exact blocked_output_false (by omega) hmin.wf hmin.computes g hg he a b cc hfn bb hbb
  have hlive := gates_live_of_lengthMinimal hmin g (by omega)
  have hdeg : gateOutDeg c g = 1 := by omega
  obtain ⟨t, ht, hgt⟩ := exists_reader_of_pos hlive
  have hgi : refsInpB (c.getD g GATE_DEFAULT) m = true := by
    rw [getD_eq_get_of_lt c g hg]
    rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
    · unfold refsInpB; rw [hl]; simp
    · unfold refsInpB; rw [hr]; simp
  have hti := private_reader_no_shared_input hmin ht hdeg hgt hgi
  have htm : t ∉ inpReaders c m := by
    intro h
    have := (List.mem_filter.mp h).2
    rw [hti] at this
    contradiction
  have htr : t ∈ gateReaders c g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hgt⟩
  apply blocked_union_witness hm hmin.wf hmin.computes g hg a b cc bb hfn hbb
    (t :: inpReaders c m) (List.nodup_cons.mpr ⟨htm, inpReaders_nodup c m⟩)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inr htr
    · exact Or.inl hq
  · simp only [List.length_cons, inpReaders_length]
    omega

end KnuthBlockedReaders
