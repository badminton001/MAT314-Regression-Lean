#!/usr/bin/env bash
# 单文件检查脚本（lake env 在本机失效，手动拼 LEAN_PATH）
# 用法: ./check.sh Mat314/Ch09/Collinearity.lean
set -u
PROJ="D:/lean4/projects/mat314-regression-lean"
LP="$PROJ/.lake/build/lib/lean;D:/lean4/packages/mathlib/.lake/build/lib/lean"
for d in plausible LeanSearchClient Qq aesop batteries importGraph proofwidgets Cli; do
  LP="$LP;D:/lean4/packages/$d/.lake/build/lib/lean"
done
export LEAN_PATH="$LP"
cd "$PROJ" || exit 1
lean "$@" 2>&1
