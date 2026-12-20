# Knuth's conjecture for MOD 3 in Lean

This standalone Lean 4 project studies the minimum number of binary gates computing the predicate $|x| = r \pmod 3$ on $n$ bits. Each gate has an arbitrary two-input truth table. Constants, fan-out and output complementation are free.

For $n\ge 3$ the conjectured minimum is

$$
L(n,r)=3n-5-[n+r\equiv 0\pmod 3].
$$

**Work in progress.** The general equality is conditional. [MainTheorem.lean](KnuthConjecture/MainTheorem.lean) exposes the remaining hypothesis `KnuthNet.NetworkStep`. [Induction.lean](KnuthConjecture/Induction.lean) proves that the conjecture is equivalent to the equality case on full cubes from seven inputs onward.

Lean verifies the following results without that hypothesis.

- A matching upper construction for every length and residue, with all input indices in range.
- The lower bound $3n-11$ for every length and residue.
- Exact minima for $n\le 6$ and the critical residue $r\equiv 2\pmod 3$ at $n=7$.
- Algebraic degree $n-[n+r\equiv0\pmod3]$ for $n\ge2$.

## Build

Install the Lean toolchain specified by [lean-toolchain](lean-toolchain) and run

```sh
lake build --log-level=warning --wfail
```

All proofs are included. The package has no external Lake dependencies. The source library was extracted and adapted from the [circuit-complexity project](https://github.com/aristk/circuit-complexity/tree/45e80acf54d6ac1f783699b31d6fd52292986db5/formal) and includes subsequent work on reversible networks.
