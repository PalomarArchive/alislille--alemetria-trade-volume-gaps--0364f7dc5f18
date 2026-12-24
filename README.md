# Alemetria: Trade Volume Gaps
Research by A. V. Blinkova: *О гипотезе о пробелах в спектре объёмов комбинаторных обменов с повторяющимися блоками* (preprint dated 13 December 2026; version dated 14 December 2026; DOI recorded in the supplied preprint: 10.5281/zenodo.25166650).

The repository contains 42 source modules with 276 audited theorem and lemma declarations. Its central theorem establishes the exact volume spectrum below the threshold for nonzero integer-valued trades on a binary cube (Theorem 1 of the associated preprint). The project includes the two reachability constructions (including constant block size), the classical Kasami–Tokura classification, its coordinate normal form, and alternative proofs of the Gaps statement. The classification is a formalization of the known classical result.

Key declarations:
- `GapsVerification.gaps_theorem : GapsStatement` (unconditional)
- `GapsVerification.gaps_reachability`, `GapsVerification.gaps_reachability_constant_weight`
- `GapsVerification.kasami_tokura`, `GapsVerification.kasami_tokura_normal_form`
- `GapsVerification.gaps_via_kasami_tokura`, `GapsVerification.gaps_via_normal_form`

The mathematical statements and proof files are preserved from the checked source release. In Lean, `twiceVolume` is twice the preprint's volume, and `IsTrade` is its zero-projection condition. `VerifyStatement.lean` checks the expanded statement without hiding its defining conditions behind project notation.

## Reproduction
Use Lean 4.33.1 with the exact Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 and the eight pinned transitive packages in lake-manifest.json. Do not update dependencies. See README_RU.md and the verification folder.
On a suitable Linux environment with Lean, Lake, leanchecker, Python 3 and access to the pinned dependencies:
```sh
sha256sum -c SHA256SUMS
lake exe cache get
python3 verify_versions.py
bash check.sh full
python3 audit_project.py
```
For a provisioned, pinned Mathlib environment, the sequential command is:

```sh
python3 verify_control.py --mathlib-root /path/to/mathlib4 --out /path/to/new-output
```

The latest control run uses direct Lean commands in an empty project object directory, with the exact pinned Mathlib cache, and sequential rather than simultaneous kernel checks. On 24 December 2026, all 42 target modules compiled successfully, all 276 axiom reports passed, and the full leanchecker --fresh check completed with exit code 0. See verification/CONTROL_RU.md and verification/status.tsv.
The verification log records the compilation, axiom audit and proof-term check.

Developed within the Alemetria research programme. Mathematical research: A. V. Blinkova. The Lean formalization was developed with AI assistance.

## License
The code in this repository is licensed under Apache 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE). The associated preprint and unpublished research corpus are not covered by this license.
