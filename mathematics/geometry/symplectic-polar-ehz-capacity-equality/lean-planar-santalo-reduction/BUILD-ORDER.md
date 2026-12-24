# Replay

Use Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Place these sources in the root of a clean built checkout of that version. This launcher adds the source directory to Lean's import path, stops on failure, and leaves source files intact.

```sh
lake env sh -c '
  set -e
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -o EHZNormalizedPlanarEllipsePolar.olean EHZNormalizedPlanarEllipsePolar.lean
  lean -o EHZPlanarSymplecticPolarEuclideanArea.olean EHZPlanarSymplecticPolarEuclideanArea.lean
  lean -o EHZOrdinaryPlanarSantaloStatement.olean EHZOrdinaryPlanarSantaloStatement.lean
  lean -o EHZPlanarSantaloAntiperiodicPhase.olean EHZPlanarSantaloAntiperiodicPhase.lean
  lean -o EHZPlanarSantaloFirstHarmonicEllipse.olean EHZPlanarSantaloFirstHarmonicEllipse.lean
  lean -o EHZPlanarSantaloActualSupportData.olean EHZPlanarSantaloActualSupportData.lean
  lean -o EHZActualPlanarPolarAreaFromAngularSupport.olean EHZActualPlanarPolarAreaFromAngularSupport.lean
  lean -o EHZOrdinarySantaloFromPrimalAreaAndScalarWirtinger.olean EHZOrdinarySantaloFromPrimalAreaAndScalarWirtinger.lean
  lean -o EHZLipschitzIntervalFTCFromShiftDerivative.olean EHZLipschitzIntervalFTCFromShiftDerivative.lean
  lean -o EHZScalarPiconeIntervalEnergy.olean EHZScalarPiconeIntervalEnergy.lean
  lean -o EHZScalarPiconeSharpDirichletLimit.olean EHZScalarPiconeSharpDirichletLimit.lean
  lean -o EHZSharpScalarAntiperiodicWirtinger.olean EHZSharpScalarAntiperiodicWirtinger.lean
  lean -o EHZOrdinarySantaloFromPrimalArea.olean EHZOrdinarySantaloFromPrimalArea.lean
  lean -o EHZPlanarTriangleFanLebesgueArea.olean EHZPlanarTriangleFanLebesgueArea.lean
  lean -o EHZActualFiniteHalfplaneBodyTriangleFan.olean EHZActualFiniteHalfplaneBodyTriangleFan.lean
  lean -o EHZActualTangentAngularFaceMonotonicity.olean EHZActualTangentAngularFaceMonotonicity.lean
  lean -o EHZActualUniformAngularTangentPolygonFaces.olean EHZActualUniformAngularTangentPolygonFaces.lean
  lean -o EHZActualUniformTangentPolygonExactArea.olean EHZActualUniformTangentPolygonExactArea.lean
  lean -o EHZAngularMeshActualCellsAndIntegrals.olean EHZAngularMeshActualCellsAndIntegrals.lean
  lean -o EHZAngularMeshPrimalEnergyLimit.olean EHZAngularMeshPrimalEnergyLimit.lean
  lean -o EHZActualPrimalPlanarAngularAreaFromTangentPolygons.olean EHZActualPrimalPlanarAngularAreaFromTangentPolygons.lean
  lean -o EHZActualNonsmoothAngularSantalo.olean EHZActualNonsmoothAngularSantalo.lean
  lean -o EHZCapacitySaturationContactBridge.olean EHZCapacitySaturationContactBridge.lean
  lean -o EHZActualPlanarSaturationEllipse.olean EHZActualPlanarSaturationEllipse.lean
  lean -o EHZOriginalConvexBodyMinkowskiGauge.olean EHZOriginalConvexBodyMinkowskiGauge.lean
  lean -o EHZLagrangianGaugeReconstruction.olean EHZLagrangianGaugeReconstruction.lean
  lean -o EHZGenuineLagrangianReductionPolarCommutes.olean EHZGenuineLagrangianReductionPolarCommutes.lean
  lean -o EHZActualConvexBodyLagrangianReductionIdentities.olean EHZActualConvexBodyLagrangianReductionIdentities.lean
  lean EHZFullPlanarReductionAudit.lean
'
```
