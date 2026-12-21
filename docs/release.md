# Preparing a software release

## Local checks

Use a clean checkout of the intended revision. A source archive with the same files works as well.

```sh
LEAN_NUM_THREADS=1 lake build --log-level=warning --wfail
lake env lean scripts/Audit.lean
lake env leanchecker --fresh KnuthConjecture
```

The [workflow](../.github/workflows/lean.yml) runs these checks on pushes, pull requests and manual dispatch. The toolchain is pinned in [lean-toolchain](../lean-toolchain). Lake resolves no third-party packages.

The audit checks the transitive axiom dependencies of the declarations imported by the public entry point and attributed to project modules. It allows only `propext`, `Classical.choice` and `Quot.sound`. It also checks the types of `knuth` and `conjecture` and both bounds stated directly for the Hamming-weight test on $n\ge3$ bits. The lower bound allows free output complementation and the matching circuit returns the answer directly. Lean's bundled checker replays the imported declarations in a fresh environment. Inspect the types listed in the [proof guide](proof.md) when describing the release.

## Citation and archival metadata

1. Confirm the software creators and their name spellings in [CITATION.cff](../CITATION.cff) and [.zenodo.json](../.zenodo.json). Check the licensing of the source contributions and manuscripts before distribution. The repository includes the [Apache 2.0 license](../LICENSE).
2. Keep the software title, description, creators, keywords and license consistent. Match the version in [lakefile.toml](../lakefile.toml) and the citation file to the intended release tag.
3. Validate [CFF 1.2.0](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json) and the [Zenodo deposit schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json). Zenodo reads the JSON file when both formats are present. Its [metadata guide](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/) describes the integration. Verify the release version in the deposit.
4. Check the README, manuscript and proof guide against the exact release revision. Verify that `KnuthConjecture.knuth` takes only the length bound and the residue and that `KnuthConjecture.conjecture` covers all lengths.
5. When ready to publish, enable the repository in Zenodo, then create the reviewed GitHub release. Check the resulting software record, files, release tag, license and citation. Add a DOI to the documentation only after it has been assigned.

The workflow only verifies the source. It contains no publishing job, credentials or automatic release step.
