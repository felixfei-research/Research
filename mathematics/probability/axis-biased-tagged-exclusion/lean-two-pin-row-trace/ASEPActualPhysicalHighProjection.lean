import ASEPActualPhysicalHighBandSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPhysicalHighProjection (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=fun B=>g B-actualPhysicalBallProjection n hn δ g hg B

theorem actualPhysicalHighProjectionL2 (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):Summable fun B=>‖actualPhysicalHighProjection n hn δ g hg B‖^2:=by
  apply ((hg.add (actualPhysicalBallL2 n hn δ g hg)).mul_left (2:ℝ)).of_nonneg_of_le (fun _=>sq_nonneg _)
  intro B;unfold actualPhysicalHighProjection
  have ht:=norm_sub_le (g B) (actualPhysicalBallProjection n hn δ g hg B)
  have hs:‖g B-actualPhysicalBallProjection n hn δ g hg B‖^2≤(‖g B‖+‖actualPhysicalBallProjection n hn δ g hg B‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
  nlinarith [sq_nonneg (‖g B‖-‖actualPhysicalBallProjection n hn δ g hg B‖)]

theorem physicalRadius_ball (z:UnitTorus2) (δ:ℝ) (h:physicalMomentumRadius z<δ):z∈actualMomentumBall δ:=by
  let K:ℝ×ℝ:=(actualPrincipalCoord (z 0),actualPrincipalCoord (z 1))
  have h0:0≤physicalMomentumRadius z:=Real.sqrt_nonneg _
  have hδ:0<δ:=lt_of_le_of_lt h0 h
  have hsq:(physicalMomentumRadius z)^2=K.1^2+K.2^2:=Real.sq_sqrt (by positivity)
  have hK:K.1^2+K.2^2≤δ^2:=by rw [←hsq];nlinarith
  have hx:|K.1|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ.le).1;rw [sq_abs];nlinarith [sq_nonneg K.2]
  have hy:|K.2|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ.le).1;rw [sq_abs];nlinarith [sq_nonneg K.1]
  exact ⟨K,⟨⟨abs_le.mp hx,abs_le.mp hy⟩,hK⟩,actualPrincipalCoord_torus z⟩

theorem actualPhysicalHighProjection_orbit (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    physicalJointSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg) A=
       physicalJointSeq n g hg A-actualJointBallProjection δ (physicalJointSeq n g hg A):=by
  apply lp.ext;funext p
  change actualPhysicalHighProjection n hn δ g hg (jointPhysicalShift A p)=_
  unfold actualPhysicalHighProjection
  rw [actualPhysicalBallProjection_orbit]
  rfl

theorem actualPhysicalHighProjection_support (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      jointMomentumSpectrum (physicalJointSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg) A) z=0:=by
  rw [actualPhysicalHighProjection_orbit]
  let u:=physicalJointSeq n g hg A
  change ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→jointMomentumSpectrum (u-actualJointBallProjection δ u) z=0
  unfold jointMomentumSpectrum
  rw [map_sub]
  change ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      (jointMomentumSpectrum u-jointMomentumSpectrum (actualJointBallProjection δ u)) z=0
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse]
  filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum u) (ballSpectrum δ (jointMomentumSpectrum u)),ballSpectrum_ae δ (jointMomentumSpectrum u)] with z h1 h2 h3
  rw [h1,Pi.sub_apply,h2,Set.indicator_of_mem (physicalRadius_ball z δ h3),sub_self]

#print axioms actualPhysicalHighProjection_support
end
end ASEPTwoPin
