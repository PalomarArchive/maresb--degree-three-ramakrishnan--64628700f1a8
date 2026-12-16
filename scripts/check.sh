#!/usr/bin/env bash
# Check the compiled proof after `lake build`. Any failure stops the script with a nonzero status.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(awk '$1 == "replaying" { print $2 }' verification.txt | sort -u)
if [[ ${#modules[@]} -ne 37 ]]; then
    echo "Expected 37 modules in verification.txt, found ${#modules[@]}." >&2
    exit 1
fi
lake env lean -DautoImplicit=false -DwarningAsError=true CheckOriginal.lean
lake env lean --run ReplayShort.lean --audit-only
# One module at a time, since all 37 together need more than 100 GB of memory.
for m in "${modules[@]}"; do
    if ! lake env leanchecker -v "$m"; then
        echo "FAILED $m" >&2
        exit 1
    fi
done
echo "All checks passed, including ${#modules[@]} modules in the kernel."
