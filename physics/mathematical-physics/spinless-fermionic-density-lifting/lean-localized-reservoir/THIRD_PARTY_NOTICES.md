# Mathlib third-party sources

The provider reconstruction uses only the public mathlib4 revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The applicable upstream
Apache License, Version 2.0 is included in `LICENSE-Mathlib-Apache-2.0`.
The original copyright and credit notices are reproduced below. The
generated files keep their original headers unless partial extraction is
noted. All changes are listed; no provenance is inferred from a mutable branch.

PUBLIC source: https://github.com/leanprover-community/mathlib4

## `FermionicReservoir/PiProductBridge.lean`

From `Mathlib/MeasureTheory/Integral/Pi.lean`. Changes: local module-path alias.

> Copyright (c) 2023 Xavier Roblot. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Xavier Roblot

## `FermionicReservoir/Providers/PolynomialExp.lean`

From `Mathlib/Analysis/SpecialFunctions/PolynomialExp.lean`. Changes: local module-path alias.

> Copyright (c) 2023 Yury Kudryashov. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Yury Kudryashov

## `FermionicReservoir/Providers/SmoothTransition.lean`

From `Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`. Changes: local module-path alias and import-line substitutions: `Mathlib.Analysis.SpecialFunctions.PolynomialExp` → `FermionicReservoir.Providers.PolynomialExp`.

> Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Sébastien Gouëzel, Yury Kudryashov

## `FermionicReservoir/Providers/DerivProd.lean`

From `Mathlib/Analysis/Calculus/Deriv/Prod.lean`. Changes: local module-path alias.

> Copyright (c) 2019 Gabriel Ebner. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Gabriel Ebner, Yury Kudryashov, Eric Wieser

## `FermionicReservoir/TrigLipschitzBridge.lean`

From `Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean`. Changes: the bodies of `Complex.hasStrictDerivAt_sin` and `Complex.hasStrictDerivAt_cos` are extracted into a smaller import graph with new private names and qualified statements; our real derivatives and real Lipschitz corollaries are supplied in the template. The generated file explicitly marks the adaptation. This provides a routine dependency, not a novel theorem.

> Copyright (c) 2018 Chris Hughes. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson

## `FermionicReservoir/Providers/LpContinuousFunctions.lean`

From `Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean`. Changes: local module-path alias.

> Copyright (c) 2020 Rémy Degenne. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Rémy Degenne, Sébastien Gouëzel

## `FermionicReservoir/Providers/StronglyMeasurableInner.lean`

From `Mathlib/MeasureTheory/Function/StronglyMeasurable/Inner.lean`. Changes: local module-path alias.

> Copyright (c) 2021 Rémy Degenne. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Rémy Degenne, Sébastien Gouëzel

## `FermionicReservoir/Providers/RealL2.lean`

From `Mathlib/MeasureTheory/Function/L2Space.lean`. Changes: local module-path alias and import-line substitutions: `Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions` → `FermionicReservoir.Providers.LpContinuousFunctions`, `Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner` → `FermionicReservoir.Providers.StronglyMeasurableInner`.

> Copyright (c) 2021 Rémy Degenne. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Rémy Degenne

## `FermionicReservoir/Providers/NormedGroupNullSubmodule.lean`

From `Mathlib/Analysis/Normed/Group/NullSubmodule.lean`. Changes: local module-path alias.

> Copyright (c) 2024 Yoh Tanimoto. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Yoh Tanimoto

## `FermionicReservoir/Providers/TopologyPerfectPairing.lean`

From `Mathlib/Topology/Algebra/Module/PerfectPairing.lean`. Changes: local module-path alias.

> Copyright (c) 2025 Yaël Dillies, Andrew Yang. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Yaël Dillies, Andrew Yang

## `FermionicReservoir/Providers/InnerProductDual.lean`

From `Mathlib/Analysis/InnerProductSpace/Dual.lean`. Changes: local module-path alias and import-line substitutions: `Mathlib.Analysis.Normed.Group.NullSubmodule` → `FermionicReservoir.Providers.NormedGroupNullSubmodule`, `Mathlib.Topology.Algebra.Module.PerfectPairing` → `FermionicReservoir.Providers.TopologyPerfectPairing`.

> Copyright (c) 2020 Frédéric Dupuis. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Frédéric Dupuis
