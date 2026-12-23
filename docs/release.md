# Preparing the Zenodo preprint

## Local checks

Use a clean checkout of the intended revision. A source archive with the same files works as well.

```sh
LEAN_NUM_THREADS=1 lake build --log-level=warning --wfail
lake env lean scripts/Audit.lean
lake env leanchecker --fresh KnuthConjecture
```

The toolchain is pinned in [lean-toolchain](../lean-toolchain). Lake resolves no third-party packages.

The audit checks the transitive axiom dependencies of the declarations imported by the public entry point and attributed to project modules. It allows only `propext`, `Classical.choice` and `Quot.sound`. It also checks the types of `knuth` and `conjecture` and both bounds stated directly for the Hamming-weight test on $n\ge3$ bits. The lower bound allows free output complementation and the matching circuit returns the answer directly. Lean's bundled checker replays the imported declarations in a fresh environment. Inspect the types listed in the [proof guide](proof.md) when describing the release.

## Citation and archival metadata

1. Check the title, author order and [Apache 2.0 license](../LICENSE) against the [manuscript](../paper/knuth_all.tex), [preferred citation](../CITATION.cff) and [deposit metadata](../.zenodo.json). The version in [lakefile.toml](../lakefile.toml) refers to the Lean library.
2. Validate [CFF 1.2.0](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json) and the [Zenodo deposit schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json). Check the [proof guide](proof.md) against the source revision used for the PDF.
3. Use the existing Zenodo draft with [reserved DOI](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) `10.5281/zenodo.25577356`. Select **Publication → Preprint** and enter the metadata from `.zenodo.json`. A separate GitHub release would create a different record if automatic archiving is enabled.
4. Upload `knuth_all.pdf` and `knuth-conjecture-sources.zip` together. Include the Lean project, verification scripts, documentation, license and TeX source in the ZIP. Exclude the PDF, build products and Git history. Select the PDF for the default preview.
5. Before publication, compare the preview and draft citation with the PDF title page. After publication, check the DOI link and download both files to verify their contents.
