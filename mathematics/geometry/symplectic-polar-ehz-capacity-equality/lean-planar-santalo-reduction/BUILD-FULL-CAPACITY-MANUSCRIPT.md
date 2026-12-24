# Full-manuscript replay

Use Lean 4.24.0 and a built Mathlib checkout at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In a clean scratch copy of the Mathlib project root, copy the 28 previous source files and eight new source files from this directory, and the eight previous contact-to-ellipsoid source files from `../lean/`. Copy `EHZFullCapacityManuscriptAudit.lean` as well. The exact original locations and SHA-256 pins are listed in `SHA256SUMS-FULL-CAPACITY-MANUSCRIPT` (paths relative to this directory). The old scoped audit drivers are optional and need not be copied.

Run from that scratch project root. The following dependency order stops on error and never overwrites sources.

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
  lean -o EHZQuarterTurnRigidity.olean EHZQuarterTurnRigidity.lean
  lean -o EHZMintyPrerequisites.olean EHZMintyPrerequisites.lean
  lean -o EHZContactPlaneSubgradientRotation.olean EHZContactPlaneSubgradientRotation.lean
  lean -o EHZAttainedMintySelection.olean EHZAttainedMintySelection.lean
  lean -o EHZOriginalGaugeOfLinearMinty.olean EHZOriginalGaugeOfLinearMinty.lean
  lean -o EHZContactGaugeRigidity.olean EHZContactGaugeRigidity.lean
  lean -o EHZPositiveSymplecticSquareRoot.olean EHZPositiveSymplecticSquareRoot.lean
  lean -o EHZNormalizedBodySymplecticEllipsoid.olean EHZNormalizedBodySymplecticEllipsoid.lean
  lean -o EHZActualContactPlaneCoordinates.olean EHZActualContactPlaneCoordinates.lean
  lean -o EHZActualContactPlaneSaturation.olean EHZActualContactPlaneSaturation.lean
  lean -o EHZActualNormalizedReductionConsequences.olean EHZActualNormalizedReductionConsequences.lean
  lean -o EHZActualNormalizedBodyCompleteRigidity.olean EHZActualNormalizedBodyCompleteRigidity.lean
  lean -o EHZActualCapacityPolarityScaling.olean EHZActualCapacityPolarityScaling.lean
  lean -o EHZActualHilbertPolarBody.olean EHZActualHilbertPolarBody.lean
  lean -o EHZActualCapacityEqualityClassification.olean EHZActualCapacityEqualityClassification.lean
  lean -o EHZActualCapacityMainManuscript.olean EHZActualCapacityMainManuscript.lean
  lean EHZFullCapacityManuscriptAudit.lean
'
```

The combined importer checks 88 named declarations and displays the exact main theorem and capacity-interface statement. The six capacity-theory premises are explicit hypotheses, not kernel axioms.
