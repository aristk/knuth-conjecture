# Reading the formalization

The public module is `KnuthConjecture`. The table lists names in the namespace `KnuthConjecture`. Importing it also loads the auxiliary theorems in `KnuthNet`, `KnuthChart` and `KnuthEquality`.

Start with [MainTheorem](../KnuthConjecture/MainTheorem.lean). The only hypothesis of `knuth` is $3\le n$. For arbitrary $n,r$, `(conjecture n r).lower` applies to every circuit satisfying `Realizes`, and `(conjecture n r).attained` supplies a witness. The proof of the network inequality used in both results is `KnuthNet.main_step.network`.

| File | Names to inspect | Meaning |
| --- | --- | --- |
| [BooleanFunctions](../KnuthConjecture/BooleanFunctions.lean) | `Bits`, `weight`, `mod3`, `residue` | The input is a function from `Fin n` to `Bool`. The target compares Hamming weight and $r$ modulo three. |
| [Circuits](../KnuthConjecture/Circuits.lean) | `OnInputs`, `Realizes`, `Realizes.on_stream`, `realizes_of_stream` | An acyclic binary circuit and a free output phase. Restricting the input indices preserves the gate count. |
| [Complexity](../KnuthConjecture/Complexity.lean) | `Minimum`, `complexity_spec`, `predicted`, `construction` | Exactness requires a lower bound against all legal circuits and a witness of the stated size. |
| [AlgebraicDegree](../KnuthConjecture/AlgebraicDegree.lean) | `degree_finite`, `nonlinear_count` | Exact degree for $n\ge2$ and the induced bound on the number of AND gates in a normalized circuit. |
| [LowerBounds](../KnuthConjecture/LowerBounds.lean) | `gate_bound`, `exact_small`, `seven_lower`, `seven_critical` | General and small-case lower bounds. |
| [Complement](../KnuthConjecture/Complement.lean) | `complexity_complement` | Complementing every input interchanges the two noncritical residues. |
| [Induction](../KnuthConjecture/Induction.lean) | `conjecture_iff_cube`, `conjecture_iff_no_candidate` | Two equivalent formulations of the full conjecture. |
| [MainTheorem](../KnuthConjecture/MainTheorem.lean) | `knuth`, `conjecture` | The formula for $n\ge3$ and the exact minimum for every length. |

## From circuits to the equality case

A gate can use any truth table on two bits. Source wires can be constants, input bits or outputs of earlier gates. A wire can feed several gates. Complementing an intermediate signal is absorbed into the truth tables of its readers. The free phase on the designated output also handles the one-bit complement without a gate.

For $n\ge3$ put $\delta=[n+r\equiv0\pmod3]$. The construction uses $3n-5-\delta$ gates. The exact degree over $\mathbb F_2$ is $n-\delta$. This constrains the number of nonlinear gates, leaving the total count to be proved separately.

[CubeStep](../KnuthConjecture/Small/KnuthEquality.lean) says that any normalized circuit of size exactly $3n-6$ for $n\ge7$ must compute the critical residue. The induction proves that a smallest counterexample would have precisely this size. This uses the already established small cases. The alternative `Candidate` statement uses the first length at which the conjecture fails. Complementation reduces the search to $(n+r)\bmod3=1$.

## Network argument

In a normalized affine chart, $f$ denotes the dimension and $m$ the number of real, distinct nonzero forms. In a chart without auxiliary forms the potential is $Q=6f-2m$. With $a$ auxiliary forms the potential decreases by $6a$. The price $V$ adds the number of primary inputs to the gate count. Linear equations of width $w$ contribute $w-2$ to the latter. The network represents a reversible system of linear equations followed by an acyclic ordinary circuit.

[NetworkStep](../KnuthConjecture/Network/Transfer.lean) states $Q\le V+5$ on accepting, triangle-free, noncritical charts with $Q\ge16$, for networks minimized as in [Best](../KnuthConjecture/Network/Best.lean). The transfer theorem `knuth_of_network` takes this inequality as an argument. [PairEnd](../KnuthConjecture/Network/PairEnd.lean) and [MainInduction](../KnuthConjecture/Network/MainInduction.lean) supply its proof.

The proof of estimate A in chapter 6 starts from the weaker $Q\le V+6$. The [exception](../KnuthConjecture/Network/Descent.lean) allows $Q\le V+7$ when $f=4$, $m=5$, the five directions sum to zero and exactly one point is accepted.

[JointInduction](../KnuthConjecture/Network/JointInduction.lean) proves that `Remaining` is equivalent to A together with the triangle-free sharpened bound `Sharp`. Its two fields concern a repeated primary in a violation and the equality case at larger potential. `joint_five` proves both network estimates through rank five. [FullRank](../KnuthConjecture/Network/FullRank.lean) proves the read-rank assertion at equality given A through the current rank.

[FourthSharp](../KnuthConjecture/Network/FourthSharp.lean) proves criticality of triangle-free equalities at index $k=2f-m=4$ and $Q\ge20$. Together with [IndexFour](../KnuthConjecture/Network/IndexFour.lean), this leaves only $k\ge5$ and $Q\ge22$ in both fields of `Remaining`.

The triangle argument strengthens the induction hypothesis. [TriangleBalance](../KnuthConjecture/Network/TriangleBalance.lean) defines the balance condition `Aligned` and [PortStep](../KnuthConjecture/Network/PortStep.lean) describes the two private inputs of each triangle. [TriangleHit](../KnuthConjecture/Network/TriangleHit.lean) excludes a repeated input in a violation if a smaller equality has one direct triangle with the two reads on AND gates. This gives `lower_of_hit`.

For a triangle with two read signs, fixing either one to the transmitting phase gives equality in smaller rank. [MergedPorts](../KnuthConjecture/Network/MergedPorts.lean) excludes a new triangle there under the induction hypotheses. [SharedShift](../KnuthConjecture/Network/SharedShift.lean) combines the two projected symmetries by comparing them where both fixed signs transmit. [HeavyTable](../KnuthConjecture/Network/HeavyTable.lean) handles potential twenty, where the opposite side tests five independent signs with one parity available. These results yield `hit_six` and restrict the repeated-input case to $f\ge8$ and $Q\ge26$.

[MainInduction](../KnuthConjecture/Network/MainInduction.lean) proves `MainStep.network`. Its hypothesis rules out a triangle-free `MainCase`. The rank induction proves A first. For an equality with triangles, [HiddenPorts](../KnuthConjecture/Network/HiddenPorts.lean) treats the case where every read is isolated. Otherwise [LinkedContact](../KnuthConjecture/Network/LinkedContact.lean) and [ProjectedPorts](../KnuthConjecture/Network/ProjectedPorts.lean) recover the input conditions for applying the symmetry assertion in both projections.

[DegreeBound](../KnuthConjecture/Network/DegreeBound.lean) proves `MainCase.degrees`. If a primary occurs three times, two private equations supply operands of the same AND. Equalizing three signs in [HighBalance](../KnuthConjecture/Network/HighBalance.lean) saves six units and proves balance. [Selector](../KnuthConjecture/Network/Selector.lean) turns the output of this AND into a new input that can change together with one other input. Fixing the new input leaves a smaller equality. Its symmetry would extend to the original network.

[CycleTable](../KnuthConjecture/Network/CycleTable.lean) treats the cyclic case in rank five. Fixing one of three touched positions leaves at most one XOR before an ordinary four-input circuit. With four touched positions, [FormulaShift](../KnuthConjecture/Network/FormulaShift.lean) finds a leaf that is unate or has a derivative with a nontrivial period. [FiveMotion](../KnuthConjecture/Network/FiveMotion.lean) excludes both alternatives. For a critical ordinary circuit, [CubeParity](../KnuthConjecture/Network/CubeParity.lean) bounds the number of ANDs. [FiveEnd](../KnuthConjecture/Network/FiveEnd.lean) then rules out a first AND with two private XOR inputs in the absence of the required labeling.

[Restrictions](../KnuthConjecture/Network/Restrictions.lean) transports small lower bounds to restrictions and changes of variables. [FirstPair](../KnuthConjecture/Network/FirstPair.lean) rules out a private pair when its use would have to distinguish three different rows. [OddFour](../KnuthConjecture/Network/OddFour.lean) and [OddFive](../KnuthConjecture/Network/OddFive.lean) use this argument on the odd parity section. [MixedTranslate](../KnuthConjecture/Network/MixedTranslate.lean) absorbs an extra parity into input and output phases.

The [inventory of finite checks](../paper/README.md#finite-checks-in-lean) gives each declaration and its chapter. The following dependencies explain where those calculations enter the induction.

* **Index three and index four.** [SevenTable](../KnuthConjecture/Network/SevenTable.lean) supplies the rank-five classification used in [SevenSigns](../KnuthConjecture/Network/SevenSigns.lean). In [IndexFour](../KnuthConjecture/Network/IndexFour.lean), `Violation.no_anti_six` uses its bound of ten accepting rows on each restriction. [ThreeTable](../KnuthConjecture/Network/ThreeTable.lean) locates the common gates for the pairs at index three.
* **Price bounds.** [HeavyTable](../KnuthConjecture/Network/HeavyTable.lean) handles an extra parity in the triangle argument. [SixChecks](../KnuthConjecture/Network/SixChecks.lean) treats six signs subject to one relation.
* **Primary reads.** In [DegreeBound](../KnuthConjecture/Network/DegreeBound.lean), `MainCase.degrees` uses `Selector.impossible`. Its six-sign case calls `Equality.six_inputs` in [SmallSymmetry](../KnuthConjecture/Network/SmallSymmetry.lean), which uses both checks in [SmallVariation](../KnuthConjecture/Network/SmallVariation.lean).
* **Complement labels.** [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean) uses [SixComplement](../KnuthConjecture/Network/SixComplement.lean) and [SixVariation](../KnuthConjecture/Network/SixVariation.lean) for a relation on all six signs. The former checks the input columns at rows 0 and 31, the latter excludes a change at an AND input.

Two parts of the [earlier inventory](https://github.com/aristk/knuth-conjecture/blob/9968672b7047d1eadd6d8c39cc307ebfc6d0e6dd/paper/README.md#finite-checks-in-lean) now have structural proofs.

* **Five signs.** [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean) uses [OddSeven](../KnuthConjecture/Network/OddSeven.lean) for four inputs and [OddTight](../KnuthConjecture/Network/OddTight.lean) for five. These bounds replace the two searches in `FiveOddTable`.
* **Eight signs.** For the rank-six case of [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean), [EightComplement](../KnuthConjecture/Network/EightComplement.lean) uses [EightParts](../KnuthConjecture/Network/EightParts.lean) to split the signs into two negative quadruples. [EightRank](../KnuthConjecture/Network/EightRank.lean) and [EightCount](../KnuthConjecture/Network/EightCount.lean) force two inputs of the same majority to share a blocking signal. [EightEnd](../KnuthConjecture/Network/EightEnd.lean) rules this out by varying one of them. This replaces `EightAnti`, `EightCheck` and the input-column check in `EightComplement`.

[BlockingSign](../KnuthConjecture/Network/BlockingSign.lean) proves uniqueness of an AND reading a given primary. For a repeated primary, [RepeatedCut](../KnuthConjecture/Network/RepeatedCut.lean) excludes a triangle on the blocking side. For a pair of private primaries on the same AND, [PrivatePairCut](../KnuthConjecture/Network/PrivatePairCut.lean) gives the corresponding restriction.

Estimate B allows a single additional affine form, charged three units including its input name. [PaidBound](../KnuthConjecture/Network/PaidBound.lean) derives it from A through the current rank. [BlockedPlan](../KnuthConjecture/Network/BlockedPlan.lean) forces the two arguments of a first AND in a minimal violation to come from private equations. [TriadSolo](../KnuthConjecture/Network/TriadSolo.lean) isolates three independently varying signs. [ComparatorErase](../KnuthConjecture/Network/ComparatorErase.lean) and [MixedSigns](../KnuthConjecture/Network/MixedSigns.lean) handle the residual rank-four exception.

In a `MainCase`, [BranchPrice](../KnuthConjecture/Network/BranchPrice.lean) proves that a branching sum of two primary inputs has exactly two uses outside its defining row. One restriction costs four units of potential. [ComparisonDegrees](../KnuthConjecture/Network/ComparisonDegrees.lean) and [ComparisonBlock](../KnuthConjecture/Network/ComparisonBlock.lean) locate both uses if a triangle appears under this restriction. Equalizing its signs saves seven units at a cost of six. Thus [ComparisonBalance](../KnuthConjecture/Network/ComparisonBalance.lean) excludes the triangle and proves that the original chart is balanced.

[NoSums](../KnuthConjecture/Network/NoSums.lean) proves `MainCase.no_pair_sum` even if the two summands do not appear in the defining row of the auxiliary. [LiftConflict](../KnuthConjecture/Network/LiftConflict.lean) follows a triangle in a restricted network back through the rewiring. [ProtectedLift](../KnuthConjecture/Network/ProtectedLift.lean) applies this argument to a restriction fixing three primary inputs. [NoSix](../KnuthConjecture/Network/NoSix.lean) and [BranchDegree](../KnuthConjecture/Network/BranchDegree.lean) bound the saving on a support row and the degree of an auxiliary in a packed network.

[Colliding](../KnuthConjecture/Network/Colliding.lean) excludes a branching AND operand equal up to phase to the sum of two real directions. [BlockedTriple](../KnuthConjecture/Network/BlockedTriple.lean) controls triangles after blocking an AND. [ExactStop](../KnuthConjecture/Network/ExactStop.lean) shows how a saving of six units after blocking gives an even operand under a balancing shift.

[FreeReachNetwork](../KnuthConjecture/Network/FreeReachNetwork.lean) eliminates a free input and at least three gates if both readers are XORs and changing the input affects an AND operand. [TrioCompare](../KnuthConjecture/Network/TrioCompare.lean) uses it on pairs of inputs in a four-entry row. [TrioEnd](../KnuthConjecture/Network/TrioEnd.lean) proves `Trio.branch` and `Trio.private_end` by comparing the restrictions with the blocking face.

## The first AND

The proof of `MainStep` assumes an equality $V=Q-6$ satisfying `MainCase`. [MaxInputs](../KnuthConjecture/Network/MaxInputs.lean) maximizes the number of primary inputs among such networks for the same chart. [EarlyXor](../KnuthConjecture/Network/EarlyXor.lean) moves every XOR that can be evaluated before the first AND into the linear system. The resulting counterexample is called a `Peak`.

* **Several support rows.** [ColorRules](../KnuthConjecture/Network/ColorRules.lean) and [Measured](../KnuthConjecture/Network/Measured.lean) track two changes of the primary inputs through a restriction that saves exactly its cost. [Branch](../KnuthConjecture/Network/Branch.lean) handles branching auxiliary operands. [CycleEdges](../KnuthConjecture/Network/CycleEdges.lean) describes tight supports by their adjacent auxiliary columns. [CycleFinish](../KnuthConjecture/Network/CycleFinish.lean) and [CycleCases](../KnuthConjecture/Network/CycleCases.lean) control the other operand.
* **Private comparisons.** [ClosePair](../KnuthConjecture/Network/ClosePair.lean) compares the two phases of a short equation. [PairDisjoint](../KnuthConjecture/Network/PairDisjoint.lean) excludes a shared input. [CornerExit](../KnuthConjecture/Network/CornerExit.lean) excludes another AND reading a leaf. [TwinEnd](../KnuthConjecture/Network/TwinEnd.lean) restricts the remaining uses. In the exceptional case, [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean) proves a lower bound of eleven on the price of a five-sign test. [RareEnd](../KnuthConjecture/Network/RareEnd.lean) completes the argument by flipping two hidden inputs.
* **Classification.** [FirstCase](../KnuthConjecture/Network/FirstCase.lean) shows that in an unbalanced chart the first AND reads two primary inputs. In a balanced chart it reads two auxiliary inputs, both invariant under a shift complementing all signs. One operand allows a blocking restriction with exact savings.

## Excluding both cases

In the balanced case [SwitchFinish](../KnuthConjecture/Network/SwitchFinish.lean) proves `FrontStop.la`. On the blocked face there is a [labelling](../KnuthConjecture/Network/Labels.lean) that flips every primary input and preserves both the AND operands and the output. [DoubleDefect](../KnuthConjecture/Network/DoubleDefect.lean) locates the two AND gates that could prevent lifting the labelling. [DualBypass](../KnuthConjecture/Network/DualBypass.lean) combines the labellings from two restrictions to remove a gate. Minimality rules this out, proving `Peak.unbalanced`.

For two primary inputs, [PairProjection](../KnuthConjecture/Network/PairProjection.lean) gives a blocked face with potential $Q-4$. [ActiveMask](../KnuthConjecture/Network/ActiveMask.lean) and [PrivateBypass](../KnuthConjecture/Network/PrivateBypass.lean) exclude the full labelling for repeated and private inputs. [Fragment](../KnuthConjecture/Network/Fragment.lean) lists the possible local computations on four signs. [FragmentSelector](../KnuthConjecture/Network/FragmentSelector.lean) shows that the quartet contains the surviving member of the primary pair. Restoring the blocked sign gives a group of five.

[PairWords](../KnuthConjecture/Network/PairWords.lean) chooses two assignments of the five signs with distinct contributions modulo three and a common output coordinate. When the first AND is internal to the fragment, three distinct sums require three distinct two-bit words. At least one of the two alternatives agrees with the initial word on a coordinate. When the first AND is visible outside the fragment, the proof uses the shapes of the gates directly.

[FiveSample](../KnuthConjecture/Network/FiveSample.lean) replaces the group by one bit selecting the assignment. Its potential is $Q'=Q-10$. [PairExterior](../KnuthConjecture/Network/PairExterior.lean) and [PairEnd](../KnuthConjecture/Network/PairEnd.lean) construct a network of price $V'\le V-10$. The common coordinate saves the last unit even when two constant signals meet at one gate. The strict bound from [BinaryTest](../KnuthConjecture/Network/BinaryTest.lean) gives the contradiction

$$Q'=Q-10=V-4\ge V'+6>V'+5\ge Q'.$$

This proves `Peak.impossible` and hence `KnuthNet.main_step`. Applying `MainStep.claims` proves the joint assertions in every rank. See the [manuscript](../paper/README.md) for the mathematical argument and the [release guide](release.md) for the automated checks.
