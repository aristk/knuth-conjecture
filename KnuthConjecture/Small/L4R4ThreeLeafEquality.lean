import KnuthConjecture.Small.L4R4NonlinearConsumer
import KnuthConjecture.Small.L4R4PrimaryExtraction
import KnuthConjecture.Small.L4R9Complete

set_option autoImplicit false
namespace L4R4ThreeLeafEquality
open L4Parity
open L4Canonical
open L4SixGateActualSlack
open L4R1Counting
open L4R4PrimaryTree
open L4R4ThreeLeafRoot
open L4R4NonlinearConsumer
open L4R4PrimaryExtraction

/-- If the selected tree has three leaves, the number of degree-one
inputs is at most the number of branching XORs. See `canonical40_three_leaf_degree_one_bound`. -/
def Canonical40ThreeLeafDegreeOneBound (c : Circuit) : Prop :=
  Canonical40 c →
    NoInputAND c →
      ∀ T : SelectedPrimaryParityTree c,
        T.leaves.length = 3 →
          d1 c ≤ BX c

/-- Context-correct form of the primary-tree extraction obligation. -/
def Canonical40PrimaryTreeExtraction (c : Circuit) : Prop :=
  Canonical40 c →
    NoInputAND c →
      ∃ T : SelectedPrimaryParityTree c,
        3 ≤ T.leaves.length

theorem noInputANDParity_of_contextual_R4
    (c : Circuit)
    (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (hp2 : NoInputAND_p_le_two c)
    (hExtract : Canonical40PrimaryTreeExtraction c)
    (hBound : Canonical40ThreeLeafDegreeOneBound c) :
    L4Structural.NoInputANDParity c (q c) := by
  obtain ⟨hR9Lower, hR9Upper⟩ :=
    L4R9Complete.canonical40_R9 c hcan
  obtain ⟨T, hm⟩ := hExtract hcan hnoAnd
  exact
    noInputANDParity_of_selected_primary
      c hnoAnd T hm hp2
      (fun hlen => hBound hcan hnoAnd T hlen)
      hR9Lower hR9Upper

theorem three_leaf_private_child_lt_root
    (c : Circuit)
    (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3) :
    ∃ k : Nat, k < T.root ∧ k < c.length ∧
      (∃ a : Bool,
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
      gateOutDeg c k = 1 := by
  exact
    three_leaf_private_child
      c hcan.1.1 T.tree hlen

theorem selected_primary_tree_root_mem_BX
    (c : Circuit)
    (T : SelectedPrimaryParityTree c) :
    1 ≤ BX c := by
  have hroot : T.root < c.length :=
    PrimaryParityTree.root_lt T.tree
  obtain ⟨bias, hfn, hbranch⟩ :=
    PrimaryParityTree.root_shape T.tree
  have hfn' :
      ((c[T.root]?).getD GATE_DEFAULT).fn =
        GateFn.xorLike bias := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  have hmem : T.root ∈ bxPositions c := by
    unfold bxPositions
    apply List.mem_filter.2
    constructor
    · exact List.mem_range.2 hroot
    · simp [L4Parity.isXorGateB, hfn', hbranch]
  rw [← bxPositions_length c]
  exact list_length_ge_one_of_mem hmem

end L4R4ThreeLeafEquality
