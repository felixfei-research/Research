# Worst-cell total variation for the finite positive completion

For target conditional transition matrices whose centered restriction is the P.6 target operator, the actual finite-chain conditional rows are nonnegative and normalized and satisfy the all-time P.6 error bound divided by twice the square root of any positive lower bound on the stationary label weights. This is a bound on stationary two-time conditional laws only. It does not assert path-law approximation or optimize the state count as a function of the desired error.

## Replay

In a disposable copy of `lean-positive-completion/`, keep the pinned Lean 4.24.0 toolchain and original dependency lock. Prepare the pinned dependency checkouts and their official build cache first. The commands below do not download another cache.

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
lake env lean -o .lake/build/lib/lean/MZQuantitative.olean MZQuantitative.lean
lake env lean -o .lake/build/lib/lean/MZConcreteOperator.olean MZConcreteOperator.lean
lake env lean MZConcreteAudit.lean
lake env lean -o .lake/build/lib/lean/MZTotalVariation.olean MZTotalVariation.lean
lake env lean MZTotalVariationAudit.lean
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
```

The final audit prints the statement and kernel axioms of `MZCompletion.p6_concrete_alltime_tv`.
