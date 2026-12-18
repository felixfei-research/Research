# Finite positive completion with a reversal involution

Given a normalized nonnegative word law with common phase marginal π and symmetric sampled centered lag pairings, this supplement constructs a finite irreducible stationary CTMC with deterministic readout on doubled word states and phases. The state bound is twice the P.3 bound. The readout- and weight-preserving involution conjugates the tick and generator to their stationary adjoints. This is not ordinary detailed balance, a path-law result, or another proof of P.6.

## Replay

In a disposable copy of this directory, use the existing pinned Lean toolchain and the exact dependency checkouts and official Mathlib cache for the existing lock. Prepare them before replay; these commands do not download another cache.

```sh
set -eu
test "$(cat lean-toolchain)" = leanprover/lean4:v4.24.0
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == p["rev"]
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True).strip()
PY
lake build
lake env lean -o .lake/build/lib/lean/MZReversal.olean MZReversal.lean
lake env lean MZReversalAudit.lean
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
```

The audit prints the exact theorem statement and kernel axioms.
