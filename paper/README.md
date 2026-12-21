# Knuth's conjecture on the gate complexity of MOD 3

[Read the manuscript](knuth_all.pdf) or [open the self-contained TeX source](knuth_all.tex).

The manuscript presents an argument for every input length. Chapter 1 introduces the circuit model, gives the construction and explains how the equality case yields the formula. Chapter 6 proves the lower bound within the joint induction. Chapter 34 concludes the argument for the sharpened bound. The [Lean proof guide](../docs/proof.md) traces the formal proof to [the exact count](../KnuthConjecture/MainTheorem.lean). Some intermediate arguments differ from the manuscript.

## Rebuilding the PDF

From the repository root, run

```sh
tectonic paper/knuth_all.tex
```

The document uses PT Serif and PT Sans when available and specifies fallback fonts. Tectonic may download TeX packages on its first run. Building the Lean library requires neither TeX nor the PDF.
