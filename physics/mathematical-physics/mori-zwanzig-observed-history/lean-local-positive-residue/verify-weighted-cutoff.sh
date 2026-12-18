#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
[[ "$(lean --short-version)" == '4.24.0' ]]
[[ "$(lean --githash)" == '797c613eb9b6d4ec95db23e3e00af9ac6657f24b' ]]
[[ -n "${LEAN_PATH:-}" ]] || { echo "Run under lake env with the pinned Mathlib build" >&2; exit 2; }
check_inputs() {
sha256sum -c <<'SUMS'
17dde9f524e7254fe9313af590d759f7dde5024469764b20e143c60fbbf963a4  MZResidueAngular.lean
618a3ccb58f8a8fcf9e957e012ce23ec480d6a3afff929443fa56d40c2b70c78  MZResidueLaplace.lean
aa84e436e22de34d65fc3b735be9f5ffec96d2dc6775b778a5e57940403ebdbf  MZResidueLocal.lean
1e23f77644061e33ed0ec09881665fc1de44f5cc38ab7b8941dad80928b6e4f8  MZResidueMeromorphic.lean
db23b1693b6e43e8425c0c89a2dbff73f3ff00537463cd458bfa9b9237f58fd3  MZResidueObserved.lean
2f6adf500833f12150ee7392e330815db131164f005e131c5c3dcb8dcbfb3cf1  MZResidueRange.lean
baa395d3d553536e4633f91d767dd25d16f4c7164c54e51ce9e67c56d151d670  MZResidueSemigroup.lean
0a501c1fdc4acdbd5243b3c3a9df393bd73e62bd3fb331b764352cff40cba96f  MZStripGlobal.lean
d6e36b67543dea5f30e34621298ebd690afa2536435c4840e01cbf33f88b6bc2  MZStripLaplace.lean
4e0939390bbf6aecdfe577cd118cee497bad5470303f00dbe013d4b0b2d53b21  MZStripObserved.lean
9a6b40ae830d5c89cf5347d023ea4dce51201697c4093fdb5755f6c645f8d6d1  Verify.lean
0e28e4df77041d0882ed74181217f3149f6479d83da5797d571db65968d7e3ce  VerifyStrip.lean
d6b1cb61cad13b7c6708a9572d2d7b23c75498e740f8225055f639b9b304d148  lake-manifest.json
42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434  lean-toolchain
c1b64cfcb7ec0d548094d01a4cc0657d93cb2dbae4415c6c03d96b3ffb0d166d  MZStripSubtract.lean
fe6c03bff3066f0df6eef93ee266af94fc4c409729f585c6b15d58504267d2df  VerifyRemainder.lean
ad911045dd3e7dcc87560cf01ed6f1b9283d3d89cf227ee600eb941e7ce7f17f  MZStripAsymptoticDraft.lean
210943544e02148ecb35d94c341e1208b49f4167037b5f0b1eff8c6c7ca820ec  VerifyAsymptotic.lean
9f0620c5571bce6701e6da4f630f4a56bfd33f2d0d2ec1dab19d57e007edd765  MZStripContourDraft.lean
ecdeb8dae968320dbb2d9f538c22cb717f24fe4cfdc5f8bec24b620c3f69fb09  VerifyBromwich.lean
adf4ff1b3452294c45c399efa5791d3a8f7800613199d6be9b3cf4faaa2d5e99  MZVolterraDraft.lean
e9d3803db3cc39be9d0fa722f8224c45648a974edd77b061009dc0651e79e0fa  VerifyVolterra.lean
b0bebcdfc1d2d907f48703e7a6ae65b471f32e31405420686461309d81caba98  MZCutoffPicardDraft.lean
184f07ff91f781b15fde1c0622fb6ec09955de66e2173c2c182da2ad88117e3b  VerifyCutoffVariation.lean
b303f673a8733dac67ba5d7b842782532514e6cba5240736dc441bd48ef1169d  MZCutoffFirstPassDraft.lean
96524b4fe37901de1ec3e236a59ec3e09899c08f590c88c4b4f1513f7985892b  VerifyCutoffFirstPass.lean
9acc857fd2ebd27d7aa3de88c4f7288a8cae0fe0ef468ae66a640d02d1698a6f  MZCutoffDichotomyDraft.lean
9f4b4c0311dcea07b78f95b3625a55db1ed7616de220003cac77965d70942c0f  MZCutoffFastTailDraft.lean
37f83c5ae3e03cbd7a09cac728470c8f0617aeb16b356dc10c50799f2300966d  VerifyCutoffDichotomy.lean
acfa1806e3259be4ad467ba2a55107e2596ca3beadb5179bad0fef8dce2989ec  MZCorrectedIntegratedDraft.lean
3346525ebc86aa98806ac7629f8b4404764bfdfcc391a5258110c5450283889f  MZCorrectedPicardDraft.lean
b8329e976a0696e50fed00659247c3eccd06469cd317aaf09946233135982954  VerifyCorrectedCutoff.lean
9cdb045da93b0917f9be5f3f1412ed9c91cb46aaf3f55c150e21706d4d736a1a  MZActualTimeJetDraft.lean
e3c9d8962c9e6b988254ffc8080edbbd90e2c91e5e0e42d0321576b5755c4f69  MZContourTimeJetDraft.lean
5fc84b2f998631551c6c8a27ae99b495510cb497637f119de4261b96d350cacc  MZShiftTimeJetDraft.lean
034d370bc06d3ad5cf83c6714898428c02d3cc687a0b029eec64f177f94a5978  MZTimeJetMapDraft.lean
2212244aba99247aae05fdebe8953d66248b893026744664b544f98bfd8dd083  VerifyTimeJet.lean
8135b0fce01100c6fb6b8603e49f150a9810ea15516fb3b54fc7db6c881b3501  MZActualGramDraft.lean
33a63f613b26029a221c121007ffa3feadcf28e3dfa61c61013fe925c650e69b  MZCutoffGramDraft.lean
f9b50106844b1411a28fcc5a3f4414bfc4107013c54c1b8ca5ad2f9dbae5059c  MZCutoffGramOpDraft.lean
e706e30fca4e1c30844190f3d2e2be6abda79acbe40c9758e96606fcb92607ee  VerifyActualGram.lean
576d3513f8ac27a72071cea1495d387ee446772f26a5c5b8f58b9a1a741c341f  MZActualWeightedDraft.lean
eed43f6bef966c5739b5e97d64c8900e1bdf54768f1c08dde390be4c9654826f  MZWeightedActualFamilyDraft.lean
597abc0ee59c4d7b7438d314e9c84aa014e4922763e0affc3cecd1ee6e922441  MZWeightedOperatorDraft.lean
5e34baa40ffa64bac3025716c4ed5c033902105633a48e270854d69c199f1a8d  MZWeightedYoungDraft.lean
1300b1ac7c9fc61c7d4e7ac019360029639b92232adc7514c1d5c92a527e874d  VerifyWeightedCutoff.lean
SUMS
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == p["rev"]
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True).strip()
PY
}
check_inputs
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for module in MZResidueAngular MZResidueLaplace MZResidueMeromorphic MZResidueRange MZResidueSemigroup MZResidueLocal MZResidueObserved; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 Verify.lean
for module in MZStripLaplace MZStripGlobal MZStripObserved; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 VerifyStrip.lean
lean -j1 -s65536 -o "$out/MZStripSubtract.olean" MZStripSubtract.lean
lean -j1 -s65536 VerifyRemainder.lean
lean -j1 -s65536 -o "$out/MZStripAsymptoticDraft.olean" MZStripAsymptoticDraft.lean
lean -j1 -s65536 VerifyAsymptotic.lean
lean -j1 -s65536 -o "$out/MZStripContourDraft.olean" MZStripContourDraft.lean
lean -j1 -s65536 VerifyBromwich.lean
lean -j1 -s65536 -o "$out/MZVolterraDraft.olean" MZVolterraDraft.lean
lean -j1 -s65536 VerifyVolterra.lean
lean -j1 -s65536 -o "$out/MZCutoffPicardDraft.olean" MZCutoffPicardDraft.lean
lean -j1 -s65536 VerifyCutoffVariation.lean
lean -j1 -s65536 -o "$out/MZCutoffFirstPassDraft.olean" MZCutoffFirstPassDraft.lean
lean -j1 -s65536 VerifyCutoffFirstPass.lean
lean -j1 -s65536 -o "$out/MZCutoffFastTailDraft.olean" MZCutoffFastTailDraft.lean
lean -j1 -s65536 -o "$out/MZCutoffDichotomyDraft.olean" MZCutoffDichotomyDraft.lean
lean -j1 -s65536 VerifyCutoffDichotomy.lean
lean -j1 -s65536 -o "$out/MZCorrectedPicardDraft.olean" MZCorrectedPicardDraft.lean
lean -j1 -s65536 -o "$out/MZCorrectedIntegratedDraft.olean" MZCorrectedIntegratedDraft.lean
lean -j1 -s65536 VerifyCorrectedCutoff.lean
for module in MZContourTimeJetDraft MZShiftTimeJetDraft MZActualTimeJetDraft MZTimeJetMapDraft; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 VerifyTimeJet.lean
for module in MZCutoffGramDraft MZCutoffGramOpDraft MZActualGramDraft; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 VerifyActualGram.lean
for module in MZWeightedYoungDraft MZWeightedOperatorDraft MZWeightedActualFamilyDraft MZActualWeightedDraft; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 VerifyWeightedCutoff.lean
check_inputs
