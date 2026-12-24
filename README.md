# Gaps and the Kasami–Tokura classification in Lean

**Locally machine-checked Palomar candidate. External registry verification is pending.**

This repository is a technical adaptation of the CP43 Lean development accompanying the Alemetria research programme by Alisa Vladimirovna Blinkova. The underlying Gaps manuscript is [DOI 10.5281/zenodo.25166650](https://doi.org/10.5281/zenodo.25166650). The manuscript states both the restriction on volumes and existence at each allowed volume, including with fixed block size.

| Declaration (namespace `GapsVerification`) | Intended public account |
| --- | --- |
| `gaps_theorem` | Necessity in Theorem 1 of the Gaps manuscript |
| `gaps_reachability_constant_weight` | Attainment by equal-size blocks, also in Theorem 1 |
| `kasami_tokura` | CP43 structural interface for the classical Kasami–Tokura classification, including the type-B period subspace and its dimension |
| `kasami_tokura_normal_form` | CP43 coordinate normal form for supports, not a verbatim edition of the original polynomial theorem |
| `gaps_via_kasami_tokura` | Alternative proof of the same Gaps necessity statement |
| `gaps_via_normal_form` | Alternative proof of that statement through the normal form |

The historical classification is due to T. Kasami and N. Tokura, “On the weight structure of Reed-Muller codes,” *IEEE Transactions on Information Theory* 16(6), 752–759 (1970), [DOI 10.1109/TIT.1970.1054545](https://doi.org/10.1109/TIT.1970.1054545). It is not attributed to the author of the Gaps manuscript. The two alternative proofs are not new theorem statements. No claim of independently verified novelty is made here.

The original manuscript and research direction are credited to Alisa Vladimirovna Blinkova. Generative AI was used in the proof development, Lean formalization and technical preparation. The attribution of individual contributions remains under review against the project records. Machine verification is distinct from authorship and from assessment of novelty.

## Reproduction status

The candidate uses Lean 4.35.0 and the canonical Mathlib release of the same version. The exact dependencies are pinned in the committed `lake-manifest.json`. The original verified Lean 4.33.1 release is preserved at [DOI 10.5281/zenodo.25597192](https://doi.org/10.5281/zenodo.25597192). The adaptation completed a clean Lake build of all 42 research modules and three aggregate modules on Lean 4.35.0. The technical correction uses the same transparent subspace-dimension definition in Challenge and Solution; both original statements were verified definitionally equal to the corrected versions using `rfl`. The corrected corpus then completed a Lake build and a fresh Lean kernel replay of `AlemetriaGapsReplayAll` (direct exit 0, 430.319 seconds, 2026-12-24). The audit of 276 named declarations and seven principal declarations reported only the standard permitted axioms. The original CP43 logs are historical evidence. The software licence is Apache-2.0; it does not license the cited manuscript.

The selected six statements use `AlemetriaGapsChallenge` and `AlemetriaGapsSolution`. The selection is not a full-corpus check: the Solution entry point imports 40 of the 42 project modules transitively. Separately, `AlemetriaGapsReplayAll` imports the full corpus, including `Decision` and `KTHull`. On an isolated, correctly provisioned machine, the intended local corpus checks are `lake build AlemetriaGapsReplayAll` and `lake env leanchecker --fresh AlemetriaGapsReplayAll`. Report these checks separately from the external registry report.

`comparator.json` selects six declarations. The official mechanical preflight is configured separately under `.github/workflows/palomar-preflight.yml`; external mechanical verification is distinct from the local Lean checks and from scientific peer review.
