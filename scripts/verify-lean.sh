#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root/LeanWikiLib"
command -v lake >/dev/null
lake --version

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
audit="$tmp/Audit.lean"
targets=()
printf 'import Lean\n' > "$audit"

# Include modules that have not yet been added to the umbrella import.
while IFS= read -r file; do
  mod="${file%.lean}"
  mod="${mod//\//.}"
  printf 'import %s\n' "$mod" >> "$audit"
  targets+=("+$mod")
done < <({ printf '%s\n' LeanWikiLib.lean; find LeanWikiLib -type f -name '*.lean'; } | LC_ALL=C sort -u)

sed '/^import Lean$/d' "$root/ci/AuditAxioms.lean" >> "$audit"
# Lake repeats the "designed for use with the module system" import warning for every
# transitive import of every target (over 10^6 lines once the library has ~250 modules), which
# can starve the hosted runner. Keep the full log for the checks below and print it filtered.
set +e
lake build "${targets[@]}" > "$tmp/build.log" 2>&1
build_status=$?
set -e
grep -v "which is designed for use with the module system" "$tmp/build.log" || true
echo "Suppressed module-system import warnings: $(grep -c "which is designed for use with the module system" "$tmp/build.log" || true)"
if [ "$build_status" -ne 0 ]; then
  echo "lake build failed (exit $build_status)." >&2
  exit "$build_status"
fi
if grep -E "declaration uses 'sorry'|declaration uses 'admit'" "$tmp/build.log"; then
  echo "Unfinished Lean proof detected." >&2
  exit 1
fi
lake env lean "$audit"
git diff --exit-code -- lake-manifest.json lean-toolchain
echo "LeanWiki build and axiom audit passed."
