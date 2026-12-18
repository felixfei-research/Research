# Finite-sample positive completion (§7.2)

This supplement verifies finite-sample centered lag error and the total stationary two-time operator error under the manuscript's hypotheses, not poles or path laws.

Use a disposable copy of the existing positive-completion directory with the exact public base sources at commit `ca156ed25c971b02474dd425734713ffc95b279b` and the prepared official cache for its pinned dependencies. Run from that directory:

```sh
set -eu
test "$(cat lean-toolchain)" = leanprover/lean4:v4.24.0
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == p["rev"]
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True).strip()
PY
test "$(git hash-object MZCTMC.lean)" = 20ea8896fc700ed8874be0f6c1998374178a6130
test "$(git hash-object MZConcreteOperator.lean)" = b809229f37b84482226835c9da1f2e5c30c4f66f
test "$(git hash-object MZFeature.lean)" = e843b15d05793b31d0c7a49715b863900ba1dc40
test "$(git hash-object MZLag.lean)" = 3043a9420e6a6ef464dbc91b0549596f49703fe8
test "$(git hash-object MZMoments.lean)" = b2be0920b09f49f0189aa84a246c5a45474c47bb
test "$(git hash-object MZQuantitative.lean)" = 73938a8c7dd9b008ab44f71f5c3cd6355433cee0
test "$(git hash-object MZStationary.lean)" = c9fe65251d02c988bc1d33d6f1edf6ee56b491ef
test "$(git hash-object MZTheoremSix.lean)" = 4f36451c666c2aee8de4e869dabae1cfc2228cdb
test "$(git hash-object MZTick.lean)" = 3bcaf329b31bf8be03600fc3d850c918cacfb83d
test "$(git hash-object MZUniform.lean)" = d7e3501fe927e59f5e8572912bcaef1bae4d098e
test "$(git hash-object WordRefresh.lean)" = 960a45039d9469e2700fd6aa37bfca02f3ce668a
lake build
lake env lean -o .lake/build/lib/lean/MZQuantitative.olean MZQuantitative.lean
lake env lean -o .lake/build/lib/lean/MZConcreteOperator.olean MZConcreteOperator.lean
lake env lean MZConcreteAudit.lean
lake env lean -o .lake/build/lib/lean/MZFiniteHoeffding.olean MZFiniteHoeffding.lean
lake env lean -o .lake/build/lib/lean/MZMaximalCoupling.olean MZMaximalCoupling.lean
lake env lean -o .lake/build/lib/lean/MZSampleProbability.olean MZSampleProbability.lean
lake env lean -o .lake/build/lib/lean/MZSampleWords.olean MZSampleWords.lean
lake env lean -o .lake/build/lib/lean/MZCorrectedPairs.olean MZCorrectedPairs.lean
lake env lean -o .lake/build/lib/lean/MZStoredLabel.olean MZStoredLabel.lean
lake env lean -o .lake/build/lib/lean/MZEmissionFeatures.olean MZEmissionFeatures.lean
lake env lean -o .lake/build/lib/lean/MZStoredCTMC.olean MZStoredCTMC.lean
lake env lean -o .lake/build/lib/lean/MZEmissionLag.olean MZEmissionLag.lean
lake env lean -o .lake/build/lib/lean/MZCompressedEmission.olean MZCompressedEmission.lean
lake env lean -o .lake/build/lib/lean/MZEmissionError.olean MZEmissionError.lean
lake env lean -o .lake/build/lib/lean/MZSampleCompletion.olean MZSampleCompletion.lean
lake env lean -o .lake/build/lib/lean/MZSampleTotalError.olean MZSampleTotalError.lean
lake env lean MZFiniteSampleAudit.lean
test "$(git hash-object lake-manifest.json)" = ddf549bfdfb438efec7bab5cb158c36e2c8fe791
```
