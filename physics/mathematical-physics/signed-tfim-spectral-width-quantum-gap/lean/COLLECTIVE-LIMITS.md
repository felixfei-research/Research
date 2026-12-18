# Collective full-matrix gap limits

For the zero-longitudinal-field uniform rank-one interaction with constant transverse field η>0, the full-matrix gap converges to 2√(η(η−w)) if 0≤w<η, and to zero if w=η. The subcritical sequence attains the finite lower bound in the limit. Neither a convergence rate nor an effective dipole result is asserted.

## Replay

Use a disposable checkout, and run from this `lean/` directory with Lean 4.24.0, Python 3, and Git. Prepare the official Mathlib build cache and dependency checkouts at the revisions in the existing `lake-manifest.json` beforehand. This replay does not download another cache. It modifies only the Lake configuration in the disposable checkout.

```sh
set -eu
test "$(cat lean-toolchain)" = leanprover/lean4:v4.24.0
test "$(lean --short-version)" = 4.24.0
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
python3 - <<'PY'
import json, pathlib, subprocess
lock = pathlib.Path("lake-manifest.json")
assert subprocess.check_output(["git", "hash-object", str(lock)], text=True).strip() == "6e761e05c5c5ff3a4be64f0a8fdd0b55cafdb267"
for pkg in json.loads(lock.read_text())["packages"]:
    d = ".lake/packages/" + pkg["name"]
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == pkg["rev"]
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True).strip()
p = pathlib.Path("lakefile.toml")
s = p.read_text()
assert s.count('"TFIMFullGap"]') == 1
roots = ["TFIMCollectiveCasimir","TFIMCollectiveDicke","TFIMCollectiveGapLimit","TFIMCollectiveLimit","TFIMCollectiveMinMax","TFIMCollectiveOscillatorMatch","TFIMCollectiveParity","TFIMCollectiveProbe","TFIMCollectiveRayleigh","TFIMCollectiveSharp","TFIMCollectiveTwoProbe","TFIMCollectiveWalsh","TFIMCollectiveWidth","TFIMSqueezedCutoff","TFIMSqueezedTrial"]
marker = '"TFIMFullGap"]'
assert all('"' + name + '"' not in s for name in roots)
p.write_text(s.replace(marker, '"TFIMFullGap",' + ','.join(json.dumps(name) for name in roots) + ']'))
PY
lake build
lake env lean CollectiveLimitAudit.lean
git diff --exit-code -- lake-manifest.json
```

The audit prints both named theorem statements and their kernel axiom dependencies.
