# Sources and licenses

**Finiteness in the generalized Brocard–Ramanujan problem**<br>
Adam Henriksson · [Zenodo v4](https://zenodo.org/records/25632062) · 25 December 2026

The [preprint](paper.pdf), the `FactorialHeights` sources and the original submission files are distributed under [CC BY 4.0](LICENSE). The preprint is unchanged. The fixed-degree proof modules have been adapted to the Lean 4.35.0 module system. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) give the standalone statements and the corresponding proofs.

## OpenAI library

The `OAI` directory contains the modules needed from [OpenAI’s Lean library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean), as included in the v4 archive. These files retain their original notices and [Apache 2.0 license](OAI/LICENSE). The [original Git object IDs](provenance/OAI-sources.txt) identify the files before adaptation. The integer abc theorem and the Belyi polynomial construction are used in [OpenAI.lean](FactorialHeights/OpenAI.lean) and [Belyi.lean](FactorialHeights/Belyi.lean).

Five modules incorporate [Lean 4.35.0 compatibility changes by Alex Berish](https://github.com/alex-berish/maths/tree/7f150ee2f22fc940ab1edb7b2af38062038b4cdb/OAI) under [Apache 2.0](licenses/Lean-Port-LICENSE.txt). The [upstream notice](licenses/Lean-Port-NOTICE.txt) applies to these changes. Paths below are relative to `OAI/NumberTheory/Transcendence/`.

- `Arith/Place/Defs.lean` and `Arith/Place/Value.lean`
- `Schanuel/TensorHeight/FiniteGeneration.lean` and `Schanuel/TensorHeight/Weights.lean`
- `Shared/Batcher.lean`

The [source inventory](provenance/sources.tsv) gives SHA-256 digests of the submitted Lean files, their counterparts in v4 and the five port files. Empty entries indicate that the corresponding file comes from a different source or was added here. The original [toolchain](provenance/v4-lean-toolchain), [Lake configuration](provenance/v4-lakefile.toml) and [manifest](provenance/v4-lake-manifest.json) document the build environment of the archive.
