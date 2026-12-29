import ASEPActualPalmBallisticCommonPinGlobalTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceCrossInverseFiberCauchy (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (u v:GlobalCloudL2):
    let U:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let V:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) v
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z
    let h:=fun z=>actualReferenceFiberOfSpectrum n hn V (actualReferenceVecL2 V) z
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z
    ∀ᵐ z:UnitTorus2 ∂volume,‖actualReferenceFiberMassInner n (g z) (f z)‖≤
      Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z))*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (h z)):=by
  intro U V g h f
  filter_upwards [actualReferenceSpectrum_finite n hn U,actualReferenceSpectrum_finite n hn V,
    actualReferenceInverse_fiber_equation n hn lam (t/2) hlam (by positivity) v] with z hU hV he
  let χ:=fun p:Fin 2→ℤ=>mFourier (-p) z
  have hg:actualFiberCovariant χ (g z):=actualReferenceSpectrum_covariant n hn U (actualReferenceVecL2 U) z
  have hh:actualFiberCovariant χ (h z):=actualReferenceSpectrum_covariant n hn V (actualReferenceVecL2 V) z
  have hχ:∀p,‖χ p‖=1:=fun p=>mFourier_point_norm (-p) z
  let G:=actualReferenceFiberPacked n lam (t/2) (g z) hU.1 hU.2
  let H:=actualReferenceFiberPacked n lam (t/2) (h z) hV.1 hV.2
  have hPair:inner ℂ G H=actualReferenceFiberMassInner n (g z) (f z):=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ (g z) (h z) hg hh hχ hU.1 hU.2 hV.1 hV.2]
    exact actualReferenceFiberResolventInner_eq n hn lam (t/2) χ (g z) (h z) (f z) hh hχ hU.1 hV.1 hV.2 he
  have hG:‖G‖=Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z)):=by
    have hsq:‖G‖^2=actualReferenceFiberAuxEnergy n lam t (g z):=by unfold G actualReferenceFiberAuxEnergy;rw [actualReferenceFiberPackedNorm_sq n lam (t/2) hlam.le (by positivity)];ring
    rw [←hsq,Real.sqrt_sq (norm_nonneg _)]
  have hH:‖H‖=Real.sqrt (actualReferenceFiberAuxEnergy n lam t (h z)):=by
    have hsq:‖H‖^2=actualReferenceFiberAuxEnergy n lam t (h z):=by unfold H actualReferenceFiberAuxEnergy;rw [actualReferenceFiberPackedNorm_sq n lam (t/2) hlam.le (by positivity)];ring
    rw [←hsq,Real.sqrt_sq (norm_nonneg _)]
  rw [←hPair,←hG,←hH]
  exact norm_inner_le_norm _ _

#print axioms actualReferenceCrossInverseFiberCauchy
end
end ASEPTwoPin
