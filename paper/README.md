# Mathematical manuscript

The Russian manuscript proposes a proof of the exact MOD 3 gate count. Its mathematical claims and the results checked by Lean are tracked separately in the [proof guide](../docs/proof.md).

| Document | PDF | Self-contained TeX source |
| --- | --- | --- |
| Гипотеза Кнута о числе вентилей для остатка по модулю три | [34 chapters](knuth_all.pdf) | [knuth_all.tex](knuth_all.tex) |
| От $3n-6$ до формулы Кнута | [Short companion](knuth_last_gate.pdf) | [knuth_last_gate.tex](knuth_last_gate.tex) |

The companion explains the importance of the equality case and describes a gate replacement under simultaneous complementation. Chapter 1 of the manuscript gives the model and construction. Chapter 6 is the lower-bound induction for reversible networks.

## Rebuilding the PDFs

From the repository root, run

```sh
tectonic paper/knuth_all.tex
tectonic paper/knuth_last_gate.tex
```

The documents use Cyrillic fonts. PT Serif and PT Sans were used for the included PDFs. The TeX sources include font fallbacks. Tectonic can download TeX packages during the first run. The Lean build does not use either PDF or a TeX installation.

## Source history

The main TeX file is the assembled source of the [34 original chapters](https://github.com/aristk/circuit-complexity/tree/ef43d418ce1decae4433fb1f35438a4b8d3d477b/3n/mod3). The files in its bibliography are relative to that repository. The [companion](https://github.com/aristk/circuit-complexity/blob/ea1073bc8b9b624de5c5361e0b909e1d01df199c/3n/knuth_last_gate.tex) has an updated footer and build instructions. Both sources can be typeset directly from this directory.
