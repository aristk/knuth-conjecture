# Knuth's conjecture for MOD 3 in Lean

This standalone Lean 4 project studies the minimum number of binary gates computing the predicate $|x| = r \pmod 3$ on $n$ bits. Each gate has an arbitrary two-input truth table. Constants, fan-out and output complementation are free.

For $n\ge 3$ the conjectured minimum is

$$
L(n,r)=3n-5-[n+r\equiv 0\pmod 3].
$$

**Work in progress.** The general equality is conditional. [MainTheorem.lean](KnuthConjecture/MainTheorem.lean) derives it from either `KnuthNet.NetworkStep` or the two obligations in `KnuthNet.Remaining`. [Induction.lean](KnuthConjecture/Induction.lean) proves that the conjecture is equivalent to the equality case on full cubes from seven inputs onward.

Lean verifies the following results without that hypothesis.

- A matching upper construction for every length and residue, with all input indices in range.
- The lower bound $3n-11$ for every length and residue.
- Exact minima for $n\le 6$ and the critical residue $r\equiv 2\pmod 3$ at $n=7$.
- Algebraic degree $n-[n+r\equiv0\pmod3]$ for $n\ge2$.

## Joint induction

[JointInduction.lean](KnuthConjecture/Network/JointInduction.lean) uses the rank $f$ of the input space, the number $m$ of real directions, the potential $Q=6f-2m$ for lists without auxiliary directions, and network price $V$ (gates plus input names). `Lower` is assertion A, including its rank-four exception. `Sharp` is the triangle-free part of assertion P.

[Fourteen.lean](KnuthConjecture/Network/Fourteen.lean) proves the induction step for A at every $Q<16$. The read rank argument in [DeficitRank.lean](KnuthConjecture/Network/DeficitRank.lean) covers every $Q\ge10$. At $Q=14$ and $V\le7$, two blocking phases in a read-once formula force a relation on all five signs and a unique accepting point.

[Sixteen.lean](KnuthConjecture/Network/Sixteen.lean) proves the step for A at $Q=16$ and at $Q=18$ in rank six. On a read basis, a blocking phase saves four units of price. [ShortFace.lean](KnuthConjecture/Network/ShortFace.lean) excludes a rank-five blocking phase of price seven using the parallel section. [Independent.lean](KnuthConjecture/Network/Independent.lean) transfers the four-input circuit bound to networks, including its equality case.

[SixSigns.lean](KnuthConjecture/Network/SixSigns.lean) proves both assertions for six signs in rank five, completing the induction step for A at every $Q<20$. [TableSearch.lean](KnuthConjecture/Network/TableSearch.lean) proves that a live program must pass a finite search over pairs of rows with different answers. [SixChecks.lean](KnuthConjecture/Network/SixChecks.lean) checks the finite cases with `decide +kernel`. This part can take several minutes on a clean build.

[RankFive.lean](KnuthConjecture/Network/RankFive.lean) excludes equality at $Q=14$ in rank five. As a result, a triangle-free list with $2f-m=3$ and $Q\ge18$ satisfies the strict bound $V\ge Q-5$ under the lower-bound hypotheses.

[SevenSigns.lean](KnuthConjecture/Network/SevenSigns.lean) completes the triangle-free step for $Q<20$. In rank five the two unread signs can be written as signed products on a read basis. The overlap and the sizes of their supports determine the cases in [SevenTable.lean](KnuthConjecture/Network/SevenTable.lean).

[FiveIndependent.lean](KnuthConjecture/Network/FiveIndependent.lean) treats five independent signs. When the equations cannot be unfolded, [CycleBound.lean](KnuthConjecture/Network/CycleBound.lean) bounds the number of inputs they can use. [CycleTable.lean](KnuthConjecture/Network/CycleTable.lean) checks the remaining gates even with every affine form of those inputs available. Thus `joint_five` proves both assertions unconditionally through rank five.

[FullRank.lean](KnuthConjecture/Network/FullRank.lean) proves that A through the current rank implies full read rank at $V=Q-6$ for $Q\ge16$, including lists with triangles. [PlaneRank.lean](KnuthConjecture/Network/PlaneRank.lean) rules out two independent shifts fixing all reads. With only one such nonzero shift, the first two gates force a partial period by [OneExtra.lean](KnuthConjecture/Network/OneExtra.lean), contradicting [Deficiency.lean](KnuthConjecture/Network/Deficiency.lean).

Assuming A and the triangle-free part of P in smaller ranks, `lower_without_four` proves A for $Q\ge20$ when there is no four-term dependence. This includes independent inputs. In general, `Violation.repeated` excludes the all-private case, including $Q=20$. The proof uses [FiveParity.lean](KnuthConjecture/Network/FiveParity.lean) to avoid the rank-four exception.

The open fields of `Remaining` are

- `repeated` — rule out a minimum network with $V=Q-7$ and an input read twice. Both uses are linear. By `Front.sections`, both restrictions have a triangle and attain equality at $Q-4$. The triangle-free induction hypothesis does not cover them.
- `tight` — rule out a noncritical triangle-free equality $V=Q-6$ for $Q\ge20$. Each input is read at most three times. Three uses force a four-term dependence and both restrictions again attain equality.

`remaining_iff` proves that these two goals together are equivalent to the two network assertions for all admissible lists. The implication from the network assertions to the conjecture is proved. The two goals themselves remain open.

## Build

Install the Lean toolchain specified by [lean-toolchain](lean-toolchain) and run

```sh
lake build --log-level=warning --wfail
```

All proofs are included. The package has no external Lake dependencies. The source library was extracted and adapted from the [circuit-complexity project](https://github.com/aristk/circuit-complexity/tree/45e80acf54d6ac1f783699b31d6fd52292986db5/formal) and includes subsequent work on reversible networks.
