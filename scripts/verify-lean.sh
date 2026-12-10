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
lake build "${targets[@]}" 2>&1 | tee "$tmp/build.log"
if grep -E "declaration uses 'sorry'|declaration uses 'admit'" "$tmp/build.log"; then
  echo "Unfinished Lean proof detected." >&2
  exit 1
fi
lake env lean "$audit"
git diff --exit-code -- lake-manifest.json lean-toolchain
echo "LeanWiki build and axiom audit passed."
