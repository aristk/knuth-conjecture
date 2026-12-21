# Reading the formalization

The public module is `KnuthConjecture`. The table lists names in the namespace `KnuthConjecture`. Importing it also loads the auxiliary theorems in `KnuthNet`, `KnuthChart` and `KnuthEquality`.

| File | Names to inspect | Meaning |
| --- | --- | --- |
| [BooleanFunctions](../KnuthConjecture/BooleanFunctions.lean) | `Bits`, `weight`, `mod3`, `residue` | The input is a function from `Fin n` to `Bool`. The target compares Hamming weight and $r$ modulo three. |
| [Circuits](../KnuthConjecture/Circuits.lean) | `OnInputs`, `Realizes`, `Realizes.on_stream`, `realizes_of_stream` | An acyclic binary circuit and a free output phase. Restricting the input indices preserves the gate count. |
| [Complexity](../KnuthConjecture/Complexity.lean) | `Minimum`, `complexity_spec`, `predicted`, `construction` | Exactness requires a lower bound against all legal circuits and a witness of the stated size. |
| [AlgebraicDegree](../KnuthConjecture/AlgebraicDegree.lean) | `degree_finite`, `nonlinear_count` | Exact degree for $n\ge2$ and the induced bound on the number of AND gates in a normalized circuit. |
| [LowerBounds](../KnuthConjecture/LowerBounds.lean) | `gate_bound`, `exact_small`, `seven_lower`, `seven_critical` | General and small-case lower bounds. |
| [Complement](../KnuthConjecture/Complement.lean) | `complexity_complement` | Complementing every input interchanges the two noncritical residues. |
| [Induction](../KnuthConjecture/Induction.lean) | `conjecture_iff_cube`, `conjecture_iff_no_candidate` | Two equivalent formulations of the full conjecture. |
| [MainTheorem](../KnuthConjecture/MainTheorem.lean) | `bounds`, `knuth_of_network` | Unconditional bounds and a conditional exact count. |

## From circuits to the equality case

A gate can use any truth table on two bits. Source wires can be constants, input bits or outputs of earlier gates. A wire can feed several gates. Complementing an intermediate signal is absorbed into the truth tables of its readers. The free phase on the designated output also handles the one-bit complement without a gate.

For $n\ge3$ put $\delta=[n+r\equiv0\pmod3]$. The construction uses $3n-5-\delta$ gates. The exact degree over $\mathbb F_2$ is $n-\delta$. This constrains the number of nonlinear gates, leaving the total count to be proved separately.

[CubeStep](../KnuthConjecture/Small/KnuthEquality.lean) says that any normalized circuit of size exactly $3n-6$ for $n\ge7$ must compute the critical residue. The induction proves that a smallest counterexample would have precisely this size. This uses the already established small cases. The alternative `Candidate` statement uses the first length at which the conjecture fails. Complementation reduces the search to $(n+r)\bmod3=1$.

## Network argument

In a normalized affine chart, $f$ denotes the dimension and $m$ the number of real, distinct nonzero forms. In a chart without auxiliary forms the potential is $Q=6f-2m$. With $a$ auxiliary forms the potential decreases by $6a$. The price $V$ adds the number of primary inputs to the gate count. Linear equations of width $w$ contribute $w-2$ to the latter. The network represents a reversible system of linear equations followed by an acyclic ordinary circuit.

[NetworkStep](../KnuthConjecture/Network/Transfer.lean) asks for $Q\le V+5$ on accepting, triangle-free, noncritical charts with $Q\ge16$, for networks minimized as in [Best](../KnuthConjecture/Network/Best.lean). It is sufficient for the conjecture. The statement of `knuth_of_network` takes it as an explicit argument.

The proof of estimate A in chapter 6 starts from the weaker $Q\le V+6$. The [exception](../KnuthConjecture/Network/Descent.lean) allows $Q\le V+7$ when $f=4$, $m=5$, the five directions sum to zero and exactly one point is accepted.

[JointInduction](../KnuthConjecture/Network/JointInduction.lean) proves that `Remaining` is equivalent to A together with the triangle-free sharpened bound `Sharp`. Its two fields concern a repeated primary in a violation and the equality case at larger potential. `joint_five` proves both network estimates through rank five. [FullRank](../KnuthConjecture/Network/FullRank.lean) proves the read-rank assertion at equality given A through the current rank.

[FourthSharp](../KnuthConjecture/Network/FourthSharp.lean) proves criticality of triangle-free equalities at index $k=2f-m=4$ and $Q\ge20$. Together with [IndexFour](../KnuthConjecture/Network/IndexFour.lean), this leaves only $k\ge5$ and $Q\ge22$ in both fields of `Remaining`.

The triangle argument strengthens the induction hypothesis. [TriangleBalance](../KnuthConjecture/Network/TriangleBalance.lean) defines the balance condition `Aligned` and [PortStep](../KnuthConjecture/Network/PortStep.lean) describes the two private inputs of each triangle. [TriangleHit](../KnuthConjecture/Network/TriangleHit.lean) excludes a repeated input in a violation if a smaller equality has one direct triangle with the two reads on AND gates. This gives `lower_of_hit`.

For a triangle with two read signs, fixing either one to the transmitting phase gives equality in smaller rank. [MergedPorts](../KnuthConjecture/Network/MergedPorts.lean) excludes a new triangle there under the induction hypotheses. [SharedShift](../KnuthConjecture/Network/SharedShift.lean) combines the two projected symmetries by comparing them where both fixed signs transmit. [HeavyTable](../KnuthConjecture/Network/HeavyTable.lean) handles potential twenty, where the opposite side tests five independent signs with one parity available. These results yield `hit_six` and restrict the repeated-input case to $f\ge8$ and $Q\ge26$.

[MainInduction](../KnuthConjecture/Network/MainInduction.lean) proves `MainStep.network`. Its hypothesis rules out a triangle-free `MainCase`. The rank induction proves A first. For an equality with triangles, [HiddenPorts](../KnuthConjecture/Network/HiddenPorts.lean) treats the case where every read is isolated. Otherwise [LinkedContact](../KnuthConjecture/Network/LinkedContact.lean) and [ProjectedPorts](../KnuthConjecture/Network/ProjectedPorts.lean) recover the input conditions for applying the symmetry assertion in both projections.

[DegreeBound](../KnuthConjecture/Network/DegreeBound.lean) proves `MainCase.degrees`. If a primary occurs three times, two private equations supply operands of the same AND. Equalizing three signs in [HighBalance](../KnuthConjecture/Network/HighBalance.lean) saves six units and proves balance. [Selector](../KnuthConjecture/Network/Selector.lean) turns the output of this AND into a new input that can change together with one other input. Fixing the new input leaves a smaller equality. Its symmetry would extend to the original network.

Several modules use finite calculations checked by the Lean kernel. [SixChecks](../KnuthConjecture/Network/SixChecks.lean) and [SevenTable](../KnuthConjecture/Network/SevenTable.lean) concern small lists of signs. [CycleTable](../KnuthConjecture/Network/CycleTable.lean) concerns a cyclic system in rank five. [ThreeTable](../KnuthConjecture/Network/ThreeTable.lean) checks the pairs of reads and the balance condition for equality at index three. [AuxParity](../KnuthConjecture/Network/AuxParity.lean) treats four signs and the parity of all five as inputs. [Variation](../KnuthConjecture/Network/Variation.lean) checks for an AND operand that differs between two rows. [CubeOrder](../KnuthConjecture/Network/CubeOrder.lean) and [CubeSchedule](../KnuthConjecture/Network/CubeSchedule.lean) justify the orders of gates and inputs used by [CubeVariation](../KnuthConjecture/Network/CubeVariation.lean). These calculations use `decide +kernel`.

[BlockingSign](../KnuthConjecture/Network/BlockingSign.lean) proves uniqueness of an AND reading a given primary. For a repeated primary, [RepeatedCut](../KnuthConjecture/Network/RepeatedCut.lean) excludes a triangle on the blocking side. For a pair of private primaries on the same AND, [PrivatePairCut](../KnuthConjecture/Network/PrivatePairCut.lean) gives the corresponding restriction.

Estimate B allows a single additional affine form, charged three units including its input name. [PaidBound](../KnuthConjecture/Network/PaidBound.lean) derives it from A through the current rank. [BlockedPlan](../KnuthConjecture/Network/BlockedPlan.lean) forces the two arguments of a first AND in a minimal violation to come from private equations. [TriadSolo](../KnuthConjecture/Network/TriadSolo.lean) isolates three independently varying signs. [ComparatorErase](../KnuthConjecture/Network/ComparatorErase.lean) and [MixedSigns](../KnuthConjecture/Network/MixedSigns.lean) handle the residual rank-four exception.

In a `MainCase`, [BranchPrice](../KnuthConjecture/Network/BranchPrice.lean) proves that a branching sum of two primary inputs has exactly two uses outside its defining row. One restriction costs four units of potential. [ComparisonDegrees](../KnuthConjecture/Network/ComparisonDegrees.lean) and [ComparisonBlock](../KnuthConjecture/Network/ComparisonBlock.lean) locate both uses if a triangle appears under this restriction. Equalizing its signs saves seven units at a cost of six. Thus [ComparisonBalance](../KnuthConjecture/Network/ComparisonBalance.lean) excludes the triangle and proves that the original chart is balanced.

[NoSums](../KnuthConjecture/Network/NoSums.lean) proves `MainCase.no_pair_sum` even if the two summands do not appear in the defining row of the auxiliary. [LiftConflict](../KnuthConjecture/Network/LiftConflict.lean) follows a triangle in a restricted network back through the rewiring. [ProtectedLift](../KnuthConjecture/Network/ProtectedLift.lean) applies this argument to a restriction fixing three primary inputs. [NoSix](../KnuthConjecture/Network/NoSix.lean) and [BranchDegree](../KnuthConjecture/Network/BranchDegree.lean) bound the saving on a support row and the degree of an auxiliary in a packed network.

[Colliding](../KnuthConjecture/Network/Colliding.lean) excludes a branching AND operand equal up to phase to the sum of two real directions. [BlockedTriple](../KnuthConjecture/Network/BlockedTriple.lean) controls triangles after blocking an AND. [ExactStop](../KnuthConjecture/Network/ExactStop.lean) shows how a saving of six units after blocking gives an even operand under a balancing shift.

[FreeReachNetwork](../KnuthConjecture/Network/FreeReachNetwork.lean) eliminates a free input and at least three gates if both readers are XORs and changing the input affects an AND operand. [TrioCompare](../KnuthConjecture/Network/TrioCompare.lean) uses it on pairs of inputs in a four-entry row. [TrioEnd](../KnuthConjecture/Network/TrioEnd.lean) proves `Trio.branch` and `Trio.private_end` by comparing the restrictions with the blocking face. The general case of several support rows is still needed for `MainStep`.

The [manuscript](../paper/README.md) contains the proposed continuation. The status of a Lean result can be checked directly with `#check` and `#print axioms`. The [release guide](release.md) describes the automated checks.
