# Tolerance and state count for positive observed-history completion

This verifies the quantitative state-count consequence after (P.6) of Theorem 6. For every tolerance between zero and exp(−1), explicit positive t₀ and h and a rounded block count N give an actual stationary finite positive completion with centered operator error at most ε for all times. The number of states is at most 3K²D² log²(1/ε)/ε⁶, with D the number of observed labels and explicit data-dependent K. The word-lift hypothesis supplies exact normalized sampled finite-word laws with common marginal and tested grid lags for any requested h and length, as for a stationary finite observation process. No path-law claim, lower bound, or optimality of the state count is made.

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
lake env lean -o .lake/build/lib/lean/MZStateCount.olean MZStateCount.lean
lake env lean MZStateCountAudit.lean
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
```

The final audit prints the statement and kernel axioms of `MZCompletion.p6_parameter_choice`.
