#!/usr/bin/env bash
# 单文件类型检查：./check.sh Mat314/Ch02/Anova.lean
set -u
PROJ="$(cd "$(dirname "$0")" && (pwd -W 2>/dev/null || pwd))"
PKGS="$(sed -n 's/^packagesDir = "\(.*\)"/\1/p' "$PROJ/lakefile.toml" | tr -d '\r')"
LP="$PROJ/.lake/build/lib/lean;$PKGS/mathlib/.lake/build/lib/lean"
for d in plausible LeanSearchClient Qq aesop batteries importGraph proofwidgets Cli; do
  LP="$LP;$PKGS/$d/.lake/build/lib/lean"
done
export LEAN_PATH="$LP"
cd "$PROJ" || exit 1
lean "$@" 2>&1
