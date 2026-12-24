# Routing a finite-energy flow into the walkable tree

Lean verification of the indicated part of [the manuscript](../manuscript.tex).

Checks the actual rooted downward-path token routing: unique consumption trace and finite edge-fiber congestion, finite energy of the routed infinite flow, conservation at physical vertices, and a finite stem carrying unit current from the walk root. The hypotheses provide the original walkable geometry and an abstract square-summable unit flow.

The stochastic vacancy coupling, construction and survival of the Galton–Watson genealogy, existence of its finite-energy unit flow, electrical transience theorem, and complete escape/finite-range law are not formalized here.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In a fresh working directory using the pinned dependencies, compile these files in order:

```sh
lake env lean -o PushyBetheActualConsumptionGeometry.olean PushyBetheActualConsumptionGeometry.lean
lake env lean -o PushyBetheActualInfiniteRouteEnergy.olean PushyBetheActualInfiniteRouteEnergy.lean
lake env lean -o PushyBetheActualCurrentDivergence.olean PushyBetheActualCurrentDivergence.lean
lake env lean -o PushyBetheActualRootedUnitFlow.olean PushyBetheActualRootedUnitFlow.lean
lake env lean KlingerNativeAudit.lean
```

[Verified statements and exact source hashes](native-audit.json).
