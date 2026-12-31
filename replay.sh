#!/usr/bin/env bash
set -euo pipefail
lake build M19.Statement M19.NumberFieldSumProduct M19.Audit M19
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' M19.lean M19/; then
  echo "FORBIDDEN_TOKEN_FOUND"
  exit 1
fi
echo "M19_REPLAY_OK"
