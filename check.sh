#!/usr/bin/env bash
# The first compilation is intentionally restricted to the conditional branch.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-conditional}
case "$mode" in conditional|full) ;; *) echo 'Usage: ./check.sh [conditional|full]' >&2; exit 2;; esac
modules=(Gaps Structure Period Decision Minimum CubeCore Reachability Affine ReedMuller KasamiTokuraDef KasamiTokuraBase KTMinimum RMGap PeriodDivisibility MinimalW MainTheorem)
if [[ "$mode" == full ]]; then
  targets=$(python3 -c 'import tomllib; print(*tomllib.load(open("lakefile.toml","rb"))["defaultTargets"],sep="\n")')
  mapfile -t modules <<< "$targets"
fi
mkdir -p logs_new/runs
run=$(mktemp -d "logs_new/runs/${mode}-XXXXXXXX")
echo "Run logs: $run"
for cmd in lean lake leanchecker python3; do
  if ! command -v "$cmd" >/dev/null; then echo "BLOCKER: $cmd not found" | tee "$run/blocker.txt" >&2; exit 127; fi
done
lean --version | tee "$run/lean-version.txt"
lake --version | tee "$run/lake-version.txt"
sha256sum "${modules[@]/%/.lean}" lakefile.toml lakefile.start.toml lean-toolchain lake-manifest.json check.sh audit_axioms.py > "$run/SHA256SUMS"
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  lake exe cache get 2>&1 | tee "$run/cache.txt"
fi
lake build "${modules[@]}" 2>&1 | tee "$run/build.txt"
# leanchecker --fresh recreates the entire imported environment from scratch.
# Use one import-only module with every requested module, including Decision.
replay_all() {
  local root="Replay${mode^}"
  printf 'import %s\n' "${modules[@]}" > "$run/$root.lean"
  lake env lean --root="$run" -o ".lake/build/lib/lean/$root.olean" "$run/$root.lean"
  lake env leanchecker --fresh --verbose "$root" 2>&1 | tee "$run/replay-$root.txt"
  echo "$root fresh replay exit code 0" | tee "$run/checker.txt"
}
replay_all &
pid=$!
# Replay source files to obtain actual #print axioms output, even on cached builds.
: > "$run/axioms.txt"
for m in "${modules[@]}"; do
  lake env lean "$m.lean" 2>&1 | tee "$run/axioms-$m.txt"
  cat "$run/axioms-$m.txt" >> "$run/axioms.txt"
done
python3 audit_axioms.py --stage "$mode" --build-log "$run/axioms.txt" | tee "$run/audit.txt"
wait "$pid"
sha256sum -c --quiet "$run/SHA256SUMS"
echo 'All requested build, axiom and replay commands succeeded.' | tee "$run/status.txt"
