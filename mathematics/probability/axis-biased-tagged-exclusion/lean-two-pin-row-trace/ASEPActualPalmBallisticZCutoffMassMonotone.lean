import ASEPActualPalmReferenceFiberDualScaledBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

theorem actualBallisticZCutoffMassMonotone (n:ℕ) (hn:0<n) (lam μ t w α ρ:ℝ)
    (hlam:0<lam) (hμ:0<μ) (ht:1≤t) (hα:0≤α) (hm:lam≤μ) (v:Fin 2→ℝ)
    (q:UnitTorus2→ℝ) (hq:Measurable q) (hb:∀z,0≤q z∧q z≤1) (u:GlobalCloudL2):
    actualDegreeBallisticZ n hn μ t w α ρ 8 hμ ht v (actualFixedCutoffLp n hn q hq hb u)≤
      actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u:=by
  rw [←actualBallisticZDensity_integral n hn μ t w α ρ hμ ht hα v _,←actualBallisticZDensity_integral n hn lam t w α ρ hlam ht hα v u]
  let f:=actualFixedCutoffLp n hn q hq hb u
  let U:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  let V:=actualReferenceResolventInverse n μ (t/2) hμ (by positivity) f
  have hU:=actualReferenceInverse_fiber_equation n hn lam (t/2) hlam (by positivity) u
  have hV:=actualReferenceInverse_fiber_equation n hn μ (t/2) hμ (by positivity) f
  have hS:=actualReferenceFiberBoundedMultiplier n hn q hq hb u
  apply lintegral_mono_ae
  filter_upwards [actualReferenceSpectrum_finite n hn U,actualReferenceSpectrum_finite n hn V,hU,hV,hS] with z hu hv hEq hEq' hs
  have hEq'' (B:Finset Site) (hB:B.card=n):
      (q z:ℂ)*actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B=
      (μ:ℂ)*actualReferenceFiberOfSpectrum n hn V (actualReferenceVecL2 V) z B+((t/2:ℝ):ℂ)*
        actualReferenceQ0 n (actualReferenceFiberOfSpectrum n hn V (actualReferenceVecL2 V) z) B:=(hs B).symm.trans (hEq' B hB)
  have h:=actualReferenceFiberDualScaledMassBound n hn lam μ t hlam hμ ht hm (q z) (hb z).1 _ _ _ _
    (actualReferenceSpectrum_covariant n hn U (actualReferenceVecL2 U) z)
    (actualReferenceSpectrum_covariant n hn V (actualReferenceVecL2 V) z)
    (fun p=>mFourier_point_norm (-p) z) hu.1 hu.2 hv.1 hv.2 hEq hEq''
  have hE:0≤actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z):=by unfold actualReferenceFiberAuxEnergy;positivity
  have hq2:(q z)^2≤1:=(sq_le_sq₀ (hb z).1 (by norm_num)).2 (hb z).2 |>.trans_eq (by norm_num)
  have h':actualReferenceFiberAuxEnergy n μ t (actualReferenceFiberOfSpectrum n hn V (actualReferenceVecL2 V) z)≤
      actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z):=
    h.trans (mul_le_of_le_one_left hE hq2)
  unfold actualBallisticZDensity
  dsimp only
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h' (by positivity))

#print axioms actualBallisticZCutoffMassMonotone
end
end ASEPTwoPin
