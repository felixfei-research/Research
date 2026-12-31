# Complete Oseen–Frank radial hedgehog theorem

The [existing original paper](../oseen-frank-radial-hedgehog.pdf) is fully covered by the actual formal theorem: one admissible unit field strictly lowers the original Frank energy at (1,0,8), and the same field lowers for every sufficiently small positive twist coefficient. On a nonempty open region of positive Frank parameters with the strict stability margin, the true quadratic second variation is positive for every nonzero tangent H¹₀ field; the actual normalized smooth core has zero first variation and the stated physical second variation. The radial hedgehog is neither globally minimizing nor H¹-locally minimizing there. Every near competitor has the genuine zero-trace Sobolev difference, not merely a pointwise boundary representative.

- [Complete original paper theorem](OseenActualPaperStandardMain.lean)
- [Exact kernel-printed statement](FULL-PAPER-MAIN-STATEMENT.txt)
- [Original paper and proof crosswalk](PAPER-STATEMENT-CROSSWALK.md)
- [Dependency closure](FULL-PAPER-DEPENDENCY-CLOSURE.json)
- [Native verification summary](native-audit-full-paper-main.json)
- [Full source build order](BUILD-ORDER-FULL-PAPER.txt)
- [Exact already-published Hodge smooth-approximation provider](REUSED-HODGE-PROVIDER.json)

This is the same original manuscript, not a new priority claim. The existing 66 Oseen source modules and all historical evidence remain unchanged. The 53 new Oseen source modules have 94 distinct named axiom-audit events; independently replayed earlier Oseen modules have 156 distinct events. The main theorem depends on all 119 Oseen sources, one already independently verified Hodge source (not counted as new) and the exact pinned stock closure of 3,180 modules. No additional mathematical target assumptions remain; only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are printed by the final kernel audit. The Hodge provider is used only for the generic smooth L² density component; full H¹ gradients and zero-trace density are established by actual mollification, weak derivative commutation and cutoff estimates.

## Portable full source replay

The Lake lock pins Mathlib. Use the pinned toolchain and compatible built dependency cache. The complete source order references one provider already published in the sibling Hodge project. Its exact source SHA is checked before copying it into a separate temporary build workspace. The existing Oseen source order/checksum history remains readable, and the full replay does not modify source or dependency caches.

```sh
shasum -a 256 -c SHA256SUMS
provider=../../iwaniec-martin-all-form-sharp-norm/lean/IwaniecActualCompactSmoothApprox.lean
printf '%s  %s\n' 87fcb875a16745094fd4777981ab91e605033bfd5371e1dea7741d210f642463 "$provider" | shasum -a 256 -c -
work=$(mktemp -d)
cp ./*.lean BUILD-ORDER-FULL-PAPER.txt "$work/"
cp "$provider" "$work/"
lake env sh -c 'set -e; cd "$1"; export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"; while IFS= read -r f; do lean -j1 -o "${f%.lean}.olean" -i "${f%.lean}.ilean" "$f"; done < BUILD-ORDER-FULL-PAPER.txt' sh "$work"
```

The actual native review used exact signed, independently rebuilt source and compatible pinned stock objects. The example command is a portable replay recipe; no compiled artifacts are published.

## Historical verification milestones (superseded as scope descriptions)

The following historical description is retained without alteration. Its partial-scope limitations describe the earlier release, not the now complete original paper theorem.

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
