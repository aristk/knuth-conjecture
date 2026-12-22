# Knuth's conjecture on the gate complexity of MOD 3

[Read the manuscript](knuth_all.pdf) or [open the self-contained TeX source](knuth_all.tex).

[KnuthConjecture.knuth](../KnuthConjecture/MainTheorem.lean) proves the formula for every $n\ge3$ and every residue. In the same file, `conjecture` gives a lower bound against all legal circuits and a matching circuit at every length. The minima for $n=0,1,2$ are $0,0,1$ with a free output phase.

## Following the induction

Chapter 1, §3 and [RankClaims](../KnuthConjecture/Network/MainInduction.lean) carry the same four assertions through the induction on rank. They are the lower bound A, balance, the positions of the triangle ports, and symmetry under a restriction on AND inputs. Balance and the port assertion together are P.

[KnuthNet.manuscript](../KnuthConjecture/Network/Manuscript.lean) collects A, B, Rank, P and the alternative R for the given normalized network. B and Rank follow from A. For R, a critical equality has an LA labeling if each AND reads at most one primary and each primary at an AND is private. Otherwise the proof identifies a four-sign [fragment](../KnuthConjecture/Network/Fragment.lean). This explains why the full list of obstructions is absent from the induction hypothesis.

The last two chapters exclude the critical and noncritical cases of `MainCase`. [main_step](../KnuthConjecture/Network/PairEnd.lean) and [MainStep.network](../KnuthConjecture/Network/MainInduction.lean) give the network inequality used in the [transfer to ordinary circuits](../KnuthConjecture/Network/Transfer.lean). See the [proof guide](../docs/proof.md) for the intermediate results.

## Chapter guide

The links identify the formal results used for each chapter. Some chapters prove stronger auxiliary statements or give a second proof. For instance, Chapters 11–12 analyze small circuits by hand. For the six-sign bound in Chapter 16, [TableSearch](../KnuthConjecture/Network/TableSearch.lean) proves that a circuit under the stated budget would pass a finite test, and the Lean kernel checks the negative result. The separate wire experiment in Chapter 1, §8 is only illustrative.

| Chapter | Argument and scope of the formal result | Lean modules |
| --- | --- | --- |
| 1 | The circuit model, construction and exact minimum | [Circuits](../KnuthConjecture/Circuits.lean), [Complexity](../KnuthConjecture/Complexity.lean), [MainTheorem](../KnuthConjecture/MainTheorem.lean) |
| 2 | Character sums, acceptance and shifts preserving or reversing the answer | [SignSum](../KnuthConjecture/Network/SignSum.lean), [Spectrum](../KnuthConjecture/Network/Spectrum.lean), [Labels](../KnuthConjecture/Network/Labels.lean) |
| 3 | Price under substitution, normalization and linear labels | [Normalize](../KnuthConjecture/Network/Normalize.lean), [Rebuild](../KnuthConjecture/Network/Rebuild.lean), [Labels](../KnuthConjecture/Network/Labels.lean) |
| 4 | Small potentials and the exceptional list at $Q=14$ | [DeficitRank](../KnuthConjecture/Network/DeficitRank.lean), [ShortFace](../KnuthConjecture/Network/ShortFace.lean), [Fourteen](../KnuthConjecture/Network/Fourteen.lean) |
| 5 | Assigning rows and restoring temporary ports | [Matrix](../KnuthConjecture/Network/Matrix.lean), [Minor](../KnuthConjecture/Network/Minor.lean), [Restore](../KnuthConjecture/Network/Restore.lean) |
| 6 | A by descent. Two restrictions at a repeated primary use the triangle ports in smaller rank. | [PrimaryCut](../KnuthConjecture/Network/PrimaryCut.lean), [TriangleHit](../KnuthConjecture/Network/TriangleHit.lean), [MainInduction](../KnuthConjecture/Network/MainInduction.lean) |
| 7 | B from A. The formal price already counts a read of the extra affine bit, leaving a surcharge of two. | [Paid](../KnuthConjecture/Network/Paid.lean), [PaidBound](../KnuthConjecture/Network/PaidBound.lean) |
| 8 | Rank from A. The inputs separate any two admissible assignments. | [FullRank](../KnuthConjecture/Network/FullRank.lean) |
| 9 | Which triangles can share a sign | [TriangleRead](../KnuthConjecture/Network/TriangleRead.lean), [SharedThird](../KnuthConjecture/Network/SharedThird.lean) |
| 10 | Index three. The formal proof checks the possible pairs of reads in the remaining small programs. | [ThreeGroups](../KnuthConjecture/Network/ThreeGroups.lean), [ThreeTable](../KnuthConjecture/Network/ThreeTable.lean), [ThreePorts](../KnuthConjecture/Network/ThreePorts.lean) |
| 11 | Majority. Lean tests the signals that can leave the fragment. The full classification of four-gate majority circuits is auxiliary to the paper. | [MajorityTest](../KnuthConjecture/Network/MajorityTest.lean), [SplitMajority](../KnuthConjecture/Network/SplitMajority.lean) |
| 12 | Five signs with a relation. Restriction proves the two parity bounds. The sharper price for weight one still uses a finite check. | [OddFour](../KnuthConjecture/Network/OddFour.lean), [OddFive](../KnuthConjecture/Network/OddFive.lean), [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean), [ParityPrice](../KnuthConjecture/Network/ParityPrice.lean) |
| 13 | Independent signs. The cyclic case uses a leaf of a formula. The critical case counts ANDs and studies the first one. | [CycleTable](../KnuthConjecture/Network/CycleTable.lean), [CubeLabels](../KnuthConjecture/Network/CubeLabels.lean), [CubeParity](../KnuthConjecture/Network/CubeParity.lean), [FiveEnd](../KnuthConjecture/Network/FiveEnd.lean) |
| 14 | Eliminating a free input and separating a negative quadruple | [FreePrimary](../KnuthConjecture/Network/FreePrimary.lean), [NegativeSection](../KnuthConjecture/Network/NegativeSection.lean), [QuartetRest](../KnuthConjecture/Network/QuartetRest.lean) |
| 15 | Lifting triangle ports. Two restrictions recover a common shift. At $Q=20$ the remaining parity cases use a finite test. | [DirectLift](../KnuthConjecture/Network/DirectLift.lean), [HiddenPorts](../KnuthConjecture/Network/HiddenPorts.lean), [SharedShift](../KnuthConjecture/Network/SharedShift.lean), [HeavyTable](../KnuthConjecture/Network/HeavyTable.lean) |
| 16 | Six signs in rank five. Lean orders the factors of the dependent sign and checks the remaining budgets. | [SixReduction](../KnuthConjecture/Network/SixReduction.lean), [SixChecks](../KnuthConjecture/Network/SixChecks.lean), [SixSigns](../KnuthConjecture/Network/SixSigns.lean), [SixComplement](../KnuthConjecture/Network/SixComplement.lean) |
| 17 | Tight primary restrictions and the alternative between LA and a four-sign fragment | [PrimarySaving](../KnuthConjecture/Network/PrimarySaving.lean), [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean), [Fragment](../KnuthConjecture/Network/Fragment.lean) |
| 18 | Index four. The proof uses sign moments for the strict inequality and a separate argument for complement labels. | [IndexFour](../KnuthConjecture/Network/IndexFour.lean), [Moments](../KnuthConjecture/Network/Moments.lean), [FourthSharp](../KnuthConjecture/Network/FourthSharp.lean), [EightComplement](../KnuthConjecture/Network/EightComplement.lean) |
| 19 | A branching sum of two primaries | [ComparisonBalance](../KnuthConjecture/Network/ComparisonBalance.lean), [NoSums](../KnuthConjecture/Network/NoSums.lean) |
| 20 | The price and signs on parallel sections | [ParallelPrice](../KnuthConjecture/Network/ParallelPrice.lean), [ParallelShift](../KnuthConjecture/Network/ParallelShift.lean) |
| 21 | Matching three projected signs and lifting their two independent changes | [MatchedLift](../KnuthConjecture/Network/MatchedLift.lean), [LiftConflict](../KnuthConjecture/Network/LiftConflict.lean) |
| 22 | The two phases of a direct assignment | [BlockParity](../KnuthConjecture/Network/BlockParity.lean), [NoSix](../KnuthConjecture/Network/NoSix.lean) |
| 23 | Assigning several rows and tracking the surviving ports | [MeasuredBlock](../KnuthConjecture/Network/MeasuredBlock.lean), [Multi](../KnuthConjecture/Network/Multi.lean), [ProtectedLift](../KnuthConjecture/Network/ProtectedLift.lean) |
| 24 | Bounds on branching auxiliary names | [SelectedRow](../KnuthConjecture/Network/SelectedRow.lean), [BranchDegree](../KnuthConjecture/Network/BranchDegree.lean) |
| 25 | A collision at an AND input | [CollisionBalance](../KnuthConjecture/Network/CollisionBalance.lean), [Colliding](../KnuthConjecture/Network/Colliding.lean) |
| 26 | Lifting or excluding a triangle after blocking | [BlockedTriple](../KnuthConjecture/Network/BlockedTriple.lean), [ExactStop](../KnuthConjecture/Network/ExactStop.lean) |
| 27 | Blocking a sum of three primaries | [TrioCompare](../KnuthConjecture/Network/TrioCompare.lean), [TrioEnd](../KnuthConjecture/Network/TrioEnd.lean) |
| 28 | A branching auxiliary at the first AND | [Branch](../KnuthConjecture/Network/Branch.lean) |
| 29 | A private comparison. The exceptional five-sign price is checked on both input sets. | [ClosePair](../KnuthConjecture/Network/ClosePair.lean), [PairDisjoint](../KnuthConjecture/Network/PairDisjoint.lean), [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean), [RareEnd](../KnuthConjecture/Network/RareEnd.lean) |
| 30 | Cyclic support rows of an AND input | [CycleEdges](../KnuthConjecture/Network/CycleEdges.lean), [CycleFinish](../KnuthConjecture/Network/CycleFinish.lean), [CycleCases](../KnuthConjecture/Network/CycleCases.lean) |
| 31 | Maximizing the number of primary inputs and classifying the first AND | [MaxInputs](../KnuthConjecture/Network/MaxInputs.lean), [EarlyXor](../KnuthConjecture/Network/EarlyXor.lean), [FirstCase](../KnuthConjecture/Network/FirstCase.lean) |
| 32 | An even blocking restriction. The formal proof excludes the possible fragments before lifting LA. | [SwitchFinish](../KnuthConjecture/Network/SwitchFinish.lean) |
| 33 | Comparing the two labelings rules out the critical case. | [DoubleDefect](../KnuthConjecture/Network/DoubleDefect.lean), [DualBypass](../KnuthConjecture/Network/DualBypass.lean) |
| 34 | Two primaries at the first AND. Replace five signs by one bit and finish the induction. | [PairWords](../KnuthConjecture/Network/PairWords.lean), [FiveSample](../KnuthConjecture/Network/FiveSample.lean), [PairEnd](../KnuthConjecture/Network/PairEnd.lean), [MainInduction](../KnuthConjecture/Network/MainInduction.lean), [Transfer](../KnuthConjecture/Network/Transfer.lean) |

## Rebuilding the PDF

From the repository root, run

```sh
tectonic paper/knuth_all.tex
```

The document uses PT Serif and PT Sans when available and specifies fallback fonts. Tectonic may download TeX packages on its first run. Building the Lean library requires neither TeX nor the PDF.
