import KnuthConjecture.Small.KnuthR1PairView

set_option autoImplicit false
namespace KnuthR1
open R1Star CircuitTwoBadBridge L4R1Extraction L4R1GoodCollision
open L4R1Counting L4GraphReducedMinimal L4ActualGraphCounts

theorem degree_one_good_or_bad (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) {i : Nat} (hi : i < n)
    (hinput : inpOutDeg c i = 1) :
    HasGoodBranch c i ∨ Nonempty (BadWitness c i) := by
  by_cases hg : HasGoodBranch c i
  · exact Or.inl hg
  have hj : otherInput4 i < n := by
    unfold otherInput4
    split <;> omega
  let D := KnuthR1PairView.of_computes n r hn c hmin.computes hi hj (otherInput4_ne i)
  obtain ⟨q, hq, hnl, hdep⟩ :=
    exists_nonlinear_dep_of_pairView c hmin.wf D.view D.left hinput
  obtain ⟨p, hp, hleast⟩ := L4Canonical.exists_min_of_witness
    (fun p => p < c.length ∧ IsNonlinearAt c p ∧ SynDepends c i (.gate p))
    q ⟨hq, hnl, hdep⟩
  let F : FirstNonlinear c i := {
    first := p
    first_lt := hp.1
    first_nonlinear := hp.2.1
    depends := hp.2.2
    first_min := fun t ht hnl hdep => hleast t ⟨ht, hnl, hdep⟩ }
  let profile := KnuthMenuLemmas.MOD3_profile r n (by omega)
  exact Or.inr (first_nonlinear_bad_witness_of_profile c hmin profile
    (graphReduced_of_lengthMinimal hmin profile) hinput hg F)

theorem bad_inputs_eq (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) {i j : Nat}
    (hi : i < n) (hj : j < n) (Bi : BadWitness c i) (Bj : BadWitness c j) :
    i = j := by
  by_cases hij : i = j
  · exact hij
  let D := KnuthR1PairView.of_computes n r hn c hmin.computes hi hj hij
  exact False.elim (two_bad_impossible_from_circuit c hmin.wf hij
    D.view Bi Bj D.left D.middle)

def GoodAt (c : Circuit) (i p : Nat) : Prop :=
  ∃ b : Bool, ∃ _P : PrivateXorInto c i p,
    p < c.length ∧ (c.getD p GATE_DEFAULT).fn = .xorLike b ∧ 2 ≤ gateOutDeg c p

theorem good_positions_distinct (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) {i j p q : Nat}
    (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (Gi : GoodAt c i p) (Gj : GoodAt c j q) : p ≠ q := by
  intro heq
  subst q
  obtain ⟨bi, Pi, hp, hfn, _⟩ := Gi
  obtain ⟨_, Pj, _⟩ := Gj
  let D := KnuthR1PairView.of_computes n r hn c hmin.computes hi hj hij
  exact two_private_good_same_branch_impossible c hmin.wf D.view Pi Pj hp bi hfn D.left

/-- Zero records the unique possible bad input; `p+1` records a good branch. -/
noncomputable def branchCode (c : Circuit) (i : Nat) : Nat := by
  classical
  exact if h : HasGoodBranch c i then Classical.choose h + 1 else 0

theorem branchCode_good (c : Circuit) {i : Nat} (h : HasGoodBranch c i) :
    GoodAt c i (Classical.choose h) ∧ branchCode c i = Classical.choose h + 1 := by
  exact ⟨Classical.choose_spec h, by simp [branchCode, h]⟩

theorem branchCode_injective (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) {i j : Nat}
    (hi : i < n) (hj : j < n) (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1)
    (heq : branchCode c i = branchCode c j) : i = j := by
  by_cases hgi : HasGoodBranch c i
  · obtain ⟨Gi, ei⟩ := branchCode_good c hgi
    by_cases hgj : HasGoodBranch c j
    · obtain ⟨Gj, ej⟩ := branchCode_good c hgj
      by_cases hij : i = j
      · exact hij
      exact False.elim ((good_positions_distinct n r hn c hmin hi hj hij Gi Gj) (by omega))
    · rw [ei] at heq
      simp [branchCode, hgj] at heq
  · by_cases hgj : HasGoodBranch c j
    · obtain ⟨_, ej⟩ := branchCode_good c hgj
      rw [ej] at heq
      simp [branchCode, hgi] at heq
    · obtain ⟨Bi⟩ := (degree_one_good_or_bad n r hn c hmin hi hdi).resolve_left hgi
      obtain ⟨Bj⟩ := (degree_one_good_or_bad n r hn c hmin hj hdj).resolve_left hgj
      exact bad_inputs_eq n r hn c hmin hi hj Bi Bj

theorem r1_degree_one_branching (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) : d1N n c ≤ L4Parity.BX c + 1 := by
  let inputs := (List.range n).filter (fun i => decide (inpOutDeg c i = 1))
  have hmem : ∀ i ∈ inputs, i < n ∧ inpOutDeg c i = 1 := by
    intro i hi
    simpa [inputs] using hi
  have hnd : inputs.Nodup := List.nodup_range.filter _
  have hmap : (inputs.map (branchCode c)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _ hnd
    intro i j hi hj hij heq
    exact hij (branchCode_injective n r hn c hmin (hmem i hi).1 (hmem j hj).1
      (hmem i hi).2 (hmem j hj).2 heq)
  have hsub : ∀ v ∈ inputs.map (branchCode c), v ∈ 0 :: (bxPositions c).map Nat.succ := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    by_cases hg : HasGoodBranch c i
    · obtain ⟨⟨b, P, hp, hfn, hdeg⟩, heq⟩ := branchCode_good c hg
      have hm := good_branch_mem_bxPositions c b P hp hfn hdeg
      rw [heq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
    · simp [branchCode, hg]
  have h := L4R9ListCore.nodup_subset_length_le _ _ hmap hsub
  simpa [inputs, d1N, bxPositions_length, Nat.add_comm] using h

theorem g4_edge_identity (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) :
    c.length = 2 * n - 2 + BAActual c + QActual n c + qN n c :=
  actual_g4_edge_identity n c (by omega) hmin.wf
    (graphReduced_of_lengthMinimal hmin (KnuthMenuLemmas.MOD3_profile r n (by omega)))
    (r1_degree_one_branching n r hn c hmin)

theorem size_lower_bound (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) :
    2 * n - 2 ≤ c.length := by
  obtain ⟨d, hmin, hd⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  have := g4_edge_identity n r hn d hmin
  omega

theorem slack_identity (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) :
    BAActual c + QActual n c + qN n c = c.length - (2 * n - 2) := by
  have := g4_edge_identity n r hn c hmin
  omega

theorem five_slack_eq_one (r : Nat) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length = 9) :
    BAActual c + QActual 5 c + qN 5 c = 1 := by
  have := slack_identity 5 r (by omega) c hmin
  omega

end KnuthR1
