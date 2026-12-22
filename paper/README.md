# Knuth's conjecture on the gate complexity of MOD 3

[Read the manuscript](knuth_all.pdf) or [open the self-contained TeX source](knuth_all.tex).

[KnuthConjecture.knuth](../KnuthConjecture/MainTheorem.lean) proves the formula for every $n\ge3$ and every residue. In the same file, `conjecture` gives a lower bound against all legal circuits and a matching circuit at every length. The minima for $n=0,1,2$ are $0,0,1$ with a free output phase.

## Following the induction

Chapter 1, §3 and [RankClaims](../KnuthConjecture/Network/MainInduction.lean) carry the same four assertions through the induction on rank. They are the lower bound A, balance, the positions of the triangle ports, and symmetry under a restriction on AND inputs. Balance and the port assertion together are P.

[KnuthNet.manuscript](../KnuthConjecture/Network/Manuscript.lean) collects A, B, Rank, P and the alternative R for the given normalized network. B and Rank follow from A. For R, a critical equality has an LA labeling if each AND reads at most one primary and each primary at an AND is private. Otherwise the proof identifies a four-sign [fragment](../KnuthConjecture/Network/Fragment.lean). This explains why the full list of obstructions is absent from the induction hypothesis.

The last two chapters exclude the critical and noncritical cases of `MainCase`. [main_step](../KnuthConjecture/Network/PairEnd.lean) and [MainStep.network](../KnuthConjecture/Network/MainInduction.lean) give the network inequality used in the [transfer to ordinary circuits](../KnuthConjecture/Network/Transfer.lean). See the [proof guide](../docs/proof.md) for the intermediate results.

## Chapter guide

The links identify the formal results used for each chapter. The [inventory of finite checks](#finite-checks-in-lean) records which parts of the argument Lean handles by calculation. The separate wire experiment in Chapter 1, §8 is only illustrative.

| Chapter | Argument and scope of the formal result | Lean modules |
| --- | --- | --- |
| 1 | The circuit model, construction and exact minimum | [Circuits](../KnuthConjecture/Circuits.lean), [Complexity](../KnuthConjecture/Complexity.lean), [MainTheorem](../KnuthConjecture/MainTheorem.lean) |
| 2 | Character sums, acceptance and shifts preserving or reversing the answer | [SignSum](../KnuthConjecture/Network/SignSum.lean), [Spectrum](../KnuthConjecture/Network/Spectrum.lean), [Labels](../KnuthConjecture/Network/Labels.lean) |
| 3 | Price under substitution, normalization and linear labels | [Normalize](../KnuthConjecture/Network/Normalize.lean), [Rebuild](../KnuthConjecture/Network/Rebuild.lean), [Labels](../KnuthConjecture/Network/Labels.lean) |
| 4 | Small potentials, the equality test and the exceptional list at $Q=14$. The proof of the equality bound works for any number of independent inputs. | [DeficitRank](../KnuthConjecture/Network/DeficitRank.lean), [ShortFace](../KnuthConjecture/Network/ShortFace.lean), [AgreementPrice](../KnuthConjecture/Network/AgreementPrice.lean), [Fourteen](../KnuthConjecture/Network/Fourteen.lean) |
| 5 | Assigning rows and restoring temporary ports | [Matrix](../KnuthConjecture/Network/Matrix.lean), [Minor](../KnuthConjecture/Network/Minor.lean), [Restore](../KnuthConjecture/Network/Restore.lean) |
| 6 | A by descent. Two restrictions at a repeated primary use the triangle ports in smaller rank. | [PrimaryCut](../KnuthConjecture/Network/PrimaryCut.lean), [TriangleHit](../KnuthConjecture/Network/TriangleHit.lean), [MainInduction](../KnuthConjecture/Network/MainInduction.lean) |
| 7 | B from A. The formal price already counts a read of the extra affine bit, leaving a surcharge of two. | [Paid](../KnuthConjecture/Network/Paid.lean), [PaidBound](../KnuthConjecture/Network/PaidBound.lean) |
| 8 | Rank from A. The inputs separate any two admissible assignments. | [FullRank](../KnuthConjecture/Network/FullRank.lean) |
| 9 | Which triangles can share a sign. The rank-five case of §3 also appears in Chapter 10. | [TriangleRead](../KnuthConjecture/Network/TriangleRead.lean), [SharedThird](../KnuthConjecture/Network/SharedThird.lean) |
| 10 | Index three. The [finite checks](#finite-checks-in-lean) in `SevenTable` give the groups in rank five. Section 3 uses the same restrictions, degree bound and count of XORs as Lean to locate the common gate of each pair. | [ThreeGroups](../KnuthConjecture/Network/ThreeGroups.lean), [TriTerms](../KnuthConjecture/Network/TriTerms.lean), [TriPrice](../KnuthConjecture/Network/TriPrice.lean), [TriAngle](../KnuthConjecture/Network/TriAngle.lean), [TriDegree](../KnuthConjecture/Network/TriDegree.lean), [TriMeet](../KnuthConjecture/Network/TriMeet.lean), [ThreePorts](../KnuthConjecture/Network/ThreePorts.lean) |
| 11 | Switching from majority to disjunction needs three changes. For two controls, the equality face forces two XORs and degree bounds the number of ANDs. | [EditRun](../KnuthConjecture/Network/EditRun.lean), [LastBranch](../KnuthConjecture/Network/LastBranch.lean), [CornerCount](../KnuthConjecture/Network/CornerCount.lean), [QuintDegree](../KnuthConjecture/Network/QuintDegree.lean), [SwitchBound](../KnuthConjecture/Network/SwitchBound.lean) |
| 12 | Five signs with a relation. For the positive quartet and one free sign the paper proves six gates with all names available. Lean needs only five in that case and proves six with one name omitted. The resulting price bound is ten in either case. | [OddSeven](../KnuthConjecture/Network/OddSeven.lean), [OddTight](../KnuthConjecture/Network/OddTight.lean), [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean), [ControlEnd](../KnuthConjecture/Network/ControlEnd.lean), [ControlFull](../KnuthConjecture/Network/ControlFull.lean) |
| 13 | Independent signs. The cyclic case uses a leaf of a formula. The critical case counts ANDs and studies the first one. | [CycleTable](../KnuthConjecture/Network/CycleTable.lean), [CubeLabels](../KnuthConjecture/Network/CubeLabels.lean), [CubeParity](../KnuthConjecture/Network/CubeParity.lean), [FiveEnd](../KnuthConjecture/Network/FiveEnd.lean) |
| 14 | Eliminating a free input and separating a negative quadruple | [FreePrimary](../KnuthConjecture/Network/FreePrimary.lean), [NegativeSection](../KnuthConjecture/Network/NegativeSection.lean), [QuartetRest](../KnuthConjecture/Network/QuartetRest.lean) |
| 15 | Lifting triangle ports. Two restrictions recover a common shift. At $Q=20$ a parity of three inputs costs two XORs to supply. For five inputs the two restrictions force four comparisons and four ANDs away from the fixed input. | [DirectLift](../KnuthConjecture/Network/DirectLift.lean), [HiddenPorts](../KnuthConjecture/Network/HiddenPorts.lean), [SharedShift](../KnuthConjecture/Network/SharedShift.lean), [HeavyThree](../KnuthConjecture/Network/HeavyThree.lean), [HeavyCount](../KnuthConjecture/Network/HeavyCount.lean), [HeavyDisplay](../KnuthConjecture/Network/HeavyDisplay.lean), [IndexFourPorts](../KnuthConjecture/Network/IndexFourPorts.lean) |
| 16 | Six signs in rank five. The price proof splits by the length of the relation. With a relation on all six, `SixComplement` uses the equality test and a fourth difference. Section 4 treats a negative quadruple with two free signs. `QuartetPorts` counts the XORs and `MajorityFinal` excludes three ANDs on the slice where the outside bits agree. | [SixSigns](../KnuthConjecture/Network/SixSigns.lean), [SixThree](../KnuthConjecture/Network/SixThree.lean), [SixFour](../KnuthConjecture/Network/SixFour.lean), [SixFive](../KnuthConjecture/Network/SixFive.lean), [SixFull](../KnuthConjecture/Network/SixFull.lean), [SixParity](../KnuthConjecture/Network/SixParity.lean), [SixComplement](../KnuthConjecture/Network/SixComplement.lean), [QuartetWide](../KnuthConjecture/Network/QuartetWide.lean), [QuartetTwo](../KnuthConjecture/Network/QuartetTwo.lean), [QuartetPorts](../KnuthConjecture/Network/QuartetPorts.lean), [MajorityLevel](../KnuthConjecture/Network/MajorityLevel.lean), [MajorityFinal](../KnuthConjecture/Network/MajorityFinal.lean), [QuartetSymmetry](../KnuthConjecture/Network/QuartetSymmetry.lean), [SmallSymmetry](../KnuthConjecture/Network/SmallSymmetry.lean) |
| 17 | Tight restrictions and the four-sign alternatives. `LabelsAll` and `DegreeBound` use [finite checks](#finite-checks-in-lean) through `SevenSigns`. Both use `SmallSymmetry` for six signs of rank five, now by the argument in Chapter 16, §4. | [PrimarySaving](../KnuthConjecture/Network/PrimarySaving.lean), [DegreeBound](../KnuthConjecture/Network/DegreeBound.lean), [PairedReads](../KnuthConjecture/Network/PairedReads.lean), [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean), [Fragment](../KnuthConjecture/Network/Fragment.lean) |
| 18 | Index four. [Finite checks](#finite-checks-in-lean) give the bound of ten accepting rows in `IndexFour` through `SevenSigns` and `SevenTable`. In rank six `LabelsAll` uses `EightComplement`. Two majorities and a count of the changing wires exclude an answer-reversing label. | [IndexFour](../KnuthConjecture/Network/IndexFour.lean), [FourthSharp](../KnuthConjecture/Network/FourthSharp.lean), [EightParts](../KnuthConjecture/Network/EightParts.lean), [EightCount](../KnuthConjecture/Network/EightCount.lean), [EightComplement](../KnuthConjecture/Network/EightComplement.lean), [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean) |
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
| 29 | A private comparison. The five-sign price forces one leaf to have no outside occurrence. | [ClosePair](../KnuthConjecture/Network/ClosePair.lean), [PairDisjoint](../KnuthConjecture/Network/PairDisjoint.lean), [FiveOddPrice](../KnuthConjecture/Network/FiveOddPrice.lean), [RareEnd](../KnuthConjecture/Network/RareEnd.lean) |
| 30 | Cyclic support rows of an AND input | [CycleEdges](../KnuthConjecture/Network/CycleEdges.lean), [CycleFinish](../KnuthConjecture/Network/CycleFinish.lean), [CycleCases](../KnuthConjecture/Network/CycleCases.lean) |
| 31 | Maximizing the number of primary inputs and classifying the first AND | [MaxInputs](../KnuthConjecture/Network/MaxInputs.lean), [EarlyXor](../KnuthConjecture/Network/EarlyXor.lean), [FirstCase](../KnuthConjecture/Network/FirstCase.lean) |
| 32 | An even blocking restriction. The formal proof excludes the possible fragments before lifting LA. | [SwitchFinish](../KnuthConjecture/Network/SwitchFinish.lean) |
| 33 | Comparing the two labelings rules out the critical case. | [DoubleDefect](../KnuthConjecture/Network/DoubleDefect.lean), [DualBypass](../KnuthConjecture/Network/DualBypass.lean) |
| 34 | Two primaries at the first AND. Replace five signs by one bit and finish the induction. | [PairWords](../KnuthConjecture/Network/PairWords.lean), [FiveSample](../KnuthConjecture/Network/FiveSample.lean), [PairEnd](../KnuthConjecture/Network/PairEnd.lean), [MainInduction](../KnuthConjecture/Network/MainInduction.lean), [Transfer](../KnuthConjecture/Network/Transfer.lean) |

## Finite checks in Lean

The proofs of `knuth` and `conjecture` both depend on 3 declarations in 1 module that use `decide +kernel`.

| Chapters | Module and declarations | What the kernel checks | Where the result is used |
| --- | --- | --- | --- |
| 10, 17–18 | [SevenTable](../KnuthConjecture/Network/SevenTable.lean)<br>`checked`, `few`, `rows` | Classify seven signs of rank five, realize the five input bits, and bound the number of accepting rows by ten. | [SevenSigns](../KnuthConjecture/Network/SevenSigns.lean)<br>`Seven.classify` |

The classification enters [ThreeGroups](../KnuthConjecture/Network/ThreeGroups.lean) at index three. It reaches [LabelsAll](../KnuthConjecture/Network/LabelsAll.lean) through `seven_equality` and [DegreeBound](../KnuthConjecture/Network/DegreeBound.lean) through the rank-six case of `Selector.impossible`, which uses `Equality.three_paired` in [PairedReads](../KnuthConjecture/Network/PairedReads.lean). In [IndexFour](../KnuthConjecture/Network/IndexFour.lean) the ten-row bound rules out an answer-reversing shift.

To compare this list with the current sources, run `git grep -l -F 'decide +kernel' -- KnuthConjecture` from the repository root.

## Rebuilding the PDF

From the repository root, run

```sh
tectonic paper/knuth_all.tex
```

The document uses PT Serif and PT Sans when available and specifies fallback fonts. Tectonic may download TeX packages on its first run. Building the Lean library requires neither TeX nor the PDF.
