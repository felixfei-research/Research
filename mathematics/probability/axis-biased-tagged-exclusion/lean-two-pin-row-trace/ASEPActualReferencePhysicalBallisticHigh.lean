import ASEPActualReferencePhysicalBallisticIntegrated
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferencePhysicalMomentumGap (n:ℕ) (hn:0<n) (u:FiberPairLp) (z:UnitTorus2):
    ENNReal.ofReal (4/Real.pi^2*(physicalMomentumRadius z)^2)*
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)≤
      2*(n:ℝ≥0∞)*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z):=by
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let U:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z
  let F:=actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
  have hf:F=actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) U:=by
    unfold F actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter]
    rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have h:=actualPhysicalFiberEuclideanGap n hn K U hK0 hK1
  rw [←hf] at h
  have hm:actualFiberMass n F=∑'A:JointDegreeRep n,ENNReal.ofReal (‖U A‖^2):=by
    unfold F actualReferenceFiberOfSpectrum
    exact actualCovariantFiber_mass n hn _ U (by simp [mFourier_zero])
  rw [hm]
  have hr:(physicalMomentumRadius z)^2=K.1^2+K.2^2:=by
    unfold physicalMomentumRadius K
    rw [Real.sq_sqrt (by positivity)]
    ring
  rwa [hr]

theorem actualReferencePhysicalBallisticHigh (n:ℕ) (hn:0<n) (ρ δ:ℝ) (hδ:0<δ) (v:Fin 2→ℝ) (u:FiberPairLp):
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let ell:=fun z=>Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
    ∀ᵐ z:UnitTorus2 ∂volume,δ≤physicalMomentumRadius z→
      (x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal≤
      (Real.pi^2/2)*(n:ℝ)*(|ρ| *(∑j:Fin 2,|v j|))^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2*
        (actualFiberEnergy n (f z)).toReal:=by
  intro f x ell
  filter_upwards [actualReferenceSpectrum_finite n hn u] with z hfin hz
  let R:=physicalMomentumRadius z
  let M:=(actualFiberMass n (f z)).toReal
  let E:=(actualFiberEnergy n (f z)).toReal
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  let L:=Real.log (2+((n+1:ℕ):ℝ)/δ)
  have hR:0<R:=hδ.trans_le hz
  have hS:0≤s:=by unfold s;positivity
  have hm:0≤M:=ENNReal.toReal_nonneg
  have he:0≤E:=ENNReal.toReal_nonneg
  have hgap:=actualReferencePhysicalMomentumGap n hn u z
  have hreal:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (by finiteness)) hfin.2) hgap
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hreal
  change 4/Real.pi^2*R^2*M≤2*(n:ℝ)*E at hreal
  have hRM:R^2*M≤(Real.pi^2/2)*(n:ℝ)*E:=by
    have hh:=mul_le_mul_of_nonneg_left hreal (by positivity:0≤Real.pi^2/4)
    have hp:Real.pi^2≠0:=pow_ne_zero _ Real.pi_ne_zero
    field_simp at hh
    nlinarith
  have hx:x z≤s*R:=actualReferenceFiberDrift_radius ρ v z
  have hxs:(x z)^2≤s^2*R^2:=by
    rw [←mul_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
  have hl:ell z≤L:=by
    unfold ell L
    apply Real.log_le_log (by positivity)
    gcongr
  have he0:0≤ell z:=by
    unfold ell;apply Real.log_nonneg
    have hh:0≤((n+1:ℕ):ℝ)/physicalMomentumRadius z:=by positivity
    linarith
  have hLs:(ell z)^2≤L^2:=(sq_le_sq₀ he0 (he0.trans hl)).mpr hl
  change (x z)^2*(ell z)^2*M≤(Real.pi^2/2)*(n:ℝ)*s^2*L^2*E
  calc
    _≤(s^2*R^2)*L^2*M:=mul_le_mul_of_nonneg_right (mul_le_mul hxs hLs (sq_nonneg _) (by positivity)) hm
    _=s^2*L^2*(R^2*M):=by ring
    _≤s^2*L^2*((Real.pi^2/2)*(n:ℝ)*E):=mul_le_mul_of_nonneg_left hRM (by positivity)
    _=_:=by ring

#print axioms actualReferencePhysicalBallisticHigh
end
end ASEPTwoPin
