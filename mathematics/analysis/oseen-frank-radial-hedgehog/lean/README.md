# Actual weak-H¹ Frank energy competitor and radial rescaling

Lean 4.24.0 formalization of the concrete construction in [the manuscript](../oseen-frank-radial-hedgehog.tex), with Mathlib pinned to revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

The principal verified results are:

- `OseenRecovery.actualFiniteStrictH1Competitor`: an actual finite-frequency, sphere-valued almost-everywhere H¹ competitor with square-integrable field and distributional weak gradient, continuous away from the origin, equal to the radial map on the unit sphere, and strict Frank energy lowering at `(1,0,8)`. It also establishes a nonempty open region of positive coefficients satisfying the manuscript's strict stability margin.
- `OseenRecovery.actualSmallTwistInterval`: the same competitor lowers the actual Frank energy for every sufficiently small positive twist coefficient.
- `OseenRecovery.actualStrictLoweringArbitrarilyClose`: on the constructed open positive coefficient region, actual H¹ competitors with the radial boundary representative have lower Frank energy and can be made arbitrarily close to the hedgehog in the squared H¹ distance.

The Cartesian calculation, coordinate change, integration, global weak-gradient identity including removal of the isolated origin, and radial compression identities are verified. The cited Cohen–Taylor/Kinderlehrer–Ou theorem identifying the strict stability margin with positivity of the second variation is not itself kernel-formalized here. The boundary result is a pointwise continuous representative; a separate Sobolev trace-operator identification is not formalized. No broader stability cone or classification is claimed.

The source package contains 66 Lean modules (the two previously published flat-angular modules are unchanged), and 156 declarations with only `propext`, `Classical.choice`, and `Quot.sound` in the native kernel audits. The old conditional flat-integral cut remains separately documented in [native-audit.json](native-audit.json); the present physical theorem discharges the former construction and weak-gradient premises.

## Verify

With the pinned Lake package checkouts and their compatible built Lean cache already present, run:

```sh
python3 replay.py --preflight
python3 replay.py --packages /path/to/built/pinned/.lake/packages
```

The replay verifies the package revisions and official dependency source fingerprints and compiles the project in an isolated empty output workspace. It reads existing compatible built stock artifacts, without modifying package caches, changing versions, or installing packages. The optional `--cache-overlay` points to an existing trusted object/interface tree.

The actual native isolated replay and the checksum recheck of 6,624 pinned stock artifacts succeeded. Portable input admission was also checked; a full portable dependency-source/cache validation or portable recompilation was not run in a separate built checkout.

[Exact principal theorem types](main-theorem-types.txt) · [Verification scope and replay instructions](verification.json) · [Native source/object/audit fingerprints](native-source-replay.json) · [Audited declarations](audited-declarations.tsv) · [Source SHA256 inventory](SHA256SUMS)
