#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Node.js Independent Verifier ==="
node verify/verify_gb19.mjs

echo ""
echo "=== 2. Rust Independent Verifier (fast: n=4..120) ==="
rustc -O verify/verify_gb19.rs -o /tmp/verify_gb19_rs
/tmp/verify_gb19_rs --fast
