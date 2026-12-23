# Knuth's conjecture for MOD 3 in Lean

How many binary gates does it take to test whether an $n$-bit word has Hamming weight congruent to $r$ modulo three? Each gate may implement any two-input truth table. Constants, fan-out and output complementation are free. This repository proves in Lean 4 that for $n\ge3$ the exact minimum is

$$
L(n,r)=3n-5-[n+r\equiv0\pmod3].
$$

[`KnuthConjecture.knuth`](KnuthConjecture/MainTheorem.lean) proves this equality for every residue. [`KnuthConjecture.conjecture`](KnuthConjecture/MainTheorem.lean) gives both the lower bound and a circuit attaining it for every length, including the minima $0,0,1$ at $n=0,1,2$. For $n\ge3$ the [matching circuit](KnuthConjecture/Small/KnuthUpper.lean) can return the answer without output complementation. See the [Lean proof guide](docs/proof.md) and the [mathematical manuscript](paper/README.md).

## Use the library

```lean
import KnuthConjecture

open KnuthConjecture

example {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth hn r

example : Minimum 7 0 16 := conjecture 7 0
example : Minimum 7 2 15 := conjecture 7 2

#print axioms KnuthConjecture.knuth
#print axioms KnuthConjecture.conjecture
```

## Verify locally

With [Elan](https://github.com/leanprover/elan) and the [pinned Lean toolchain](lean-toolchain), run

```sh
LEAN_NUM_THREADS=1 lake build --log-level=warning --wfail
lake env lean scripts/Audit.lean
lake env leanchecker --fresh KnuthConjecture
```

Lake has no third-party package dependencies. The single-threaded build limits peak memory use. The [audit](scripts/Audit.lean) checks the public statements and the transitive axiom dependencies of project declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The last command asks the Lean kernel to replay the proofs in a fresh environment.

The [dependency report](scripts/Dependencies.lean) lists the project declarations used by the two public theorems. Generate it after the build with

```sh
lake env lean scripts/Dependencies.lean > dependencies.tsv
```

For each root, follow the `used_by` column from a declaration back to that root. These links give one shortest path through the statements and proof terms. The [guide to the small cases](docs/proof.md#from-finite-checks-to-structural-lemmas) explains the arguments that replaced finite searches. Checking the axiom list alone cannot distinguish these two proof methods.

## Selected intermediate results

| Scope | Lean result |
| --- | --- |
| All lengths and residues | [`bounds`](KnuthConjecture/MainTheorem.lean) gives $3n-11\le L(n,r)\le\mathrm{predicted}(n,r)$. [`construction`](KnuthConjecture/Complexity.lean) supplies a matching upper-bound circuit on the specified inputs. |
| $0\le n\le 6$ | [`exact_small`](KnuthConjecture/LowerBounds.lean) proves exactness for every residue. The answers for $n=0,1,2$ are $0,0,1$. |
| $n=7$ | [`seven_lower` and `seven_critical`](KnuthConjecture/LowerBounds.lean) give at least 15 gates for every residue and exactly 15 for $r\equiv2\pmod3$. |
| $n\ge2$ | [`degree_finite`](KnuthConjecture/AlgebraicDegree.lean) gives algebraic degree $n-[n+r\equiv0\pmod3]$. |
| All lengths | [`conjecture_iff_no_candidate`](KnuthConjecture/Induction.lean) reduces the conjecture to excluding a first counterexample with $n\ge7$, one representative residue and exactly $3n-6$ gates. |

## Joint induction

[JointInduction.lean](KnuthConjecture/Network/JointInduction.lean) uses the rank $f$ of the input space, the number $m$ of real directions, the potential $Q=6f-2m$ for lists without auxiliary directions, and network price $V$ (gates plus input names). `Lower` is assertion A, including its rank-four exception. `Sharp` is the triangle-free part of assertion P.

[Fourteen.lean](KnuthConjecture/Network/Fourteen.lean) proves the induction step for A at every $Q<16$. The read rank argument in [DeficitRank.lean](KnuthConjecture/Network/DeficitRank.lean) covers every $Q\ge10$. At $Q=14$ and $V\le7$, two blocking phases in a read-once formula force a relation on all five signs and a unique accepting point.

[Sixteen.lean](KnuthConjecture/Network/Sixteen.lean) proves the step for A at $Q=16$ and at $Q=18$ in rank six. On a read basis, a blocking phase saves four units of price. [ShortFace.lean](KnuthConjecture/Network/ShortFace.lean) excludes a rank-five blocking phase of price seven using the parallel section. [Independent.lean](KnuthConjecture/Network/Independent.lean) transfers the four-input circuit bound to networks, including its equality case.

[SixSigns.lean](KnuthConjecture/Network/SixSigns.lean) proves both assertions for six signs in rank five, completing the induction step for A at every $Q<20$. The unique relation involves three, four, five or six signs. [SixFour.lean](KnuthConjecture/Network/SixFour.lean) combines the corresponding price bounds. For two free signs, [QuartetSymmetry.lean](KnuthConjecture/Network/QuartetSymmetry.lean) treats the equality case under the condition on AND ports.

[RankFive.lean](KnuthConjecture/Network/RankFive.lean) excludes equality at $Q=14$ in rank five. As a result, a triangle-free list with index $k=2f-m=3$ and $Q\ge18$ satisfies the strict bound $V\ge Q-5$ under the lower-bound hypotheses.

[SevenSigns.lean](KnuthConjecture/Network/SevenSigns.lean) completes the triangle-free step for $Q<20$. In rank five a [blocking assignment](KnuthConjecture/Network/SevenFirst.lean) forces the two unread signs to be signed products of disjoint pairs. [Counting the two colors of each pair](KnuthConjecture/Network/SevenCount.lean) gives at most ten accepting points. See the [proof guide](docs/proof.md#small-cases) for the structural arguments that replace the circuit and sign searches.

[FiveIndependent.lean](KnuthConjecture/Network/FiveIndependent.lean) treats five independent signs. When the equations cannot be unfolded, [CycleBound.lean](KnuthConjecture/Network/CycleBound.lean) bounds the number of inputs they can use. [CycleTable.lean](KnuthConjecture/Network/CycleTable.lean) reduces three touched positions to the four-input bound and handles four positions by a [read-once formula argument](KnuthConjecture/Network/FormulaShift.lean). Thus `joint_five` proves both assertions unconditionally through rank five.

[FullRank.lean](KnuthConjecture/Network/FullRank.lean) proves that A through the current rank implies full read rank at $V=Q-6$ for $Q\ge16$, including lists with triangles. [PlaneRank.lean](KnuthConjecture/Network/PlaneRank.lean) rules out two independent shifts fixing all reads. With only one such nonzero shift, the first two gates force a partial period by [OneExtra.lean](KnuthConjecture/Network/OneExtra.lean), contradicting [Deficiency.lean](KnuthConjecture/Network/Deficiency.lean).

Assuming A and the triangle-free part of P in smaller ranks, `lower_without_four` proves A for $Q\ge20$ when there is no four-term dependence. This includes independent inputs. In general, `Violation.repeated` excludes the all-private case, including $Q=20$. The proof uses [FiveParity.lean](KnuthConjecture/Network/FiveParity.lean) to avoid the rank-four exception.

[IndexFour.lean](KnuthConjecture/Network/IndexFour.lean) proves that a violation of A at $Q\ge20$ requires $k\ge5$. The argument counts linear forms at AND gates, then uses both halves of a repeated input in rank six. In particular, `lower_twenty` proves the step for A at $Q=20$ assuming A in smaller ranks.

At $k=3$ and $Q\ge16$, [ThreeGroups.lean](KnuthConjecture/Network/ThreeGroups.lean) classifies the lists attaining equality under the induction hypotheses. They consist of two disjoint triangles and one independent sign, or three disjoint triangles. [ThreeDirect.lean](KnuthConjecture/Network/ThreeDirect.lean) locates the private pairs of reads in ordinary programs. [FaceBudget.lean](KnuthConjecture/Network/FaceBudget.lean) uses the changes of phase in two triangles to bound the savings on an affine restriction from index four.

[FourthSharp.lean](KnuthConjecture/Network/FourthSharp.lean) proves that a triangle-free equality at $k=4$ and $Q\ge20$ must be critical. After unfolding the linear equations, [NoFork.lean](KnuthConjecture/Network/NoFork.lean) rules out a bottom XOR with two readers. [TwoInterior.lean](KnuthConjecture/Network/TwoInterior.lean) shows that exactly two gates have no primary input. The remaining shapes contradict the constant or linear sign sums in [Moments.lean](KnuthConjecture/Network/Moments.lean). Thus `sharp_twenty` and `lower_twenty` need only A in lower ranks.

[TrianglePorts.lean](KnuthConjecture/Network/TrianglePorts.lean) proves that the two private reads of a direct triangle feed the same AND gate, given balance in lower ranks and $Q\ge20$. [DirectLift.lean](KnuthConjecture/Network/DirectLift.lean) reduces the triangle case to lists with no direct triangle. At index four, [SharedShift.lean](KnuthConjecture/Network/SharedShift.lean) compares symmetries on the two restrictions and [HeavyDisplay.lean](KnuthConjecture/Network/HeavyDisplay.lean) treats $Q=20$. In the case of a five-bit parity, the two restrictions force disjoint sets of gates. Four XORs compare the five free inputs and four ANDs account for the degree on the other restriction. This leaves no gate to read the fixed input.

`classify_short` gives balance and the locations of the triangle ports for $Q\le20$ assuming A in lower ranks. `lower_short_step` proves A for $Q\le24$ under the same hypothesis. `lower_six` and `hit_six` prove A and the triangle property needed for A unconditionally through rank six.

The earlier formulation `remaining_iff` equates the two fields of `Remaining` with A and `Sharp` in all ranks. [MainInduction.lean](KnuthConjecture/Network/MainInduction.lean) adds balance, the triangle ports, and a symmetry assertion to the induction. Under the strengthened hypotheses in smaller ranks it proves A in the current rank and deals with every equality containing a triangle.

`MainStep` excludes a triangle-free equality $V=Q-6$ with $k\ge5$, $Q\ge22$, $f\ge6$ and no nonzero translation preserving all AND operands. In the balanced case each primary used in an AND has only one occurrence and its partner is internal.

[DegreeBound.lean](KnuthConjecture/Network/DegreeBound.lean) proves that each primary in such a network occurs once or twice. Three occurrences would give a smaller equality with an extra control bit. [SelectorBlock.lean](KnuthConjecture/Network/SelectorBlock.lean) rules out a blocking AND after the control bit is added to a different primary. [SmallSymmetry.lean](KnuthConjecture/Network/SmallSymmetry.lean) and [CubeSigns.lean](KnuthConjecture/Network/CubeSigns.lean) treat the small ranks needed to lift a symmetry through this reduction.

[BlockingSign.lean](KnuthConjecture/Network/BlockingSign.lean) shows that each primary feeds at most one AND. [PaidBound.lean](KnuthConjecture/Network/PaidBound.lean) derives the estimate $Q\le V+8$ with one extra affine input from A through the current rank. [ComparisonBalance.lean](KnuthConjecture/Network/ComparisonBalance.lean) shows that if a ternary equation defines a sum of two primaries with at least two further uses, the chart must be balanced.

[NoSums.lean](KnuthConjecture/Network/NoSums.lean) excludes a branching auxiliary equal up to phase to the XOR of two primaries. If the auxiliary feeds an AND, [Colliding.lean](KnuthConjecture/Network/Colliding.lean) extends this to any two real directions. [NoSix.lean](KnuthConjecture/Network/NoSix.lean) bounds the saving on a support row by five in a packed network. [TrioEnd.lean](KnuthConjecture/Network/TrioEnd.lean) treats a row defining an XOR of three twice-used primaries at a blocking AND.

[FirstCase.lean](KnuthConjecture/Network/FirstCase.lean) classifies the first AND in a counterexample with the largest possible number of primary inputs. [DualBypass.lean](KnuthConjecture/Network/DualBypass.lean) excludes the balanced case. The first AND must therefore read two primary inputs. [PairWords.lean](KnuthConjecture/Network/PairWords.lean) selects two assignments of five signs that agree on one output of a local subcircuit. Replacing those signs by one bit saves ten units of price. [PairEnd.lean](KnuthConjecture/Network/PairEnd.lean) uses the strict bound for the resulting instance to prove `KnuthNet.main_step`. [MainInduction.lean](KnuthConjecture/Network/MainInduction.lean) now gives the rank claims. For $n\ge4$, [lower_of_main](KnuthConjecture/MainTheorem.lean) applies A and the sharper noncritical bound directly on the full cube. The three-input case is proved separately.

## Citation and release

Arist Kojevnikov, Nikolai Chukhin, Alexander S. Kulikov, and Alexander Golovnev. *Knuth's conjecture on the gate complexity of MOD 3*. Preprint, Zenodo. [doi:10.5281/zenodo.25577356](https://doi.org/10.5281/zenodo.25577356).

See [CITATION.cff](CITATION.cff), [Zenodo metadata](.zenodo.json), the [release checklist](docs/release.md) and [LICENSE](LICENSE).
