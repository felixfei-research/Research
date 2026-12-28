import ASEPActualVacancyLowSummability
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualMomentumBall_mono {r s:ℝ} (hr:0≤r) (hrs:r≤s):actualMomentumBall r⊆actualMomentumBall s:=by
  apply Set.image_mono
  intro q hq
  exact ⟨⟨⟨by linarith [hq.1.1.1],hq.1.1.2.trans hrs⟩,
    ⟨by linarith [hq.1.2.1],hq.1.2.2.trans hrs⟩⟩,
    hq.2.trans ((sq_le_sq₀ hr (hr.trans hrs)).2 hrs)⟩

theorem jointBallMass_mono {r s:ℝ} (hr:0≤r) (hrs:r≤s) (u:JointOrbitSeq):
    (∑' p:Fin 2→ℤ,‖actualJointBallProjection r u p‖^2)≤∑' p:Fin 2→ℤ,‖actualJointBallProjection s u p‖^2:=by
  rw [←jointSpectrumParseval (actualJointBallProjection r u),←jointSpectrumParseval (actualJointBallProjection s u)]
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse]
  apply integral_mono_ae
  · have hi:Integrable (fun z=>‖ballSpectrum r (jointMomentumSpectrum u) z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (ballSpectrum r (jointMomentumSpectrum u))).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · have hi:Integrable (fun z=>‖ballSpectrum s (jointMomentumSpectrum u) z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (ballSpectrum s (jointMomentumSpectrum u))).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · filter_upwards [ballSpectrum_ae r (jointMomentumSpectrum u),ballSpectrum_ae s (jointMomentumSpectrum u)] with z hz1 hz2
    rw [hz1,hz2]
    by_cases hb:z∈actualMomentumBall r
    · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (actualMomentumBall_mono hr hrs hb)]
    · rw [Set.indicator_of_notMem hb,norm_zero,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _

theorem actualDegreeLowMass_mono (n:ℕ) (hn:0<n) {r s:ℝ} (hr:0≤r) (hrs:r≤s) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    actualDegreeLowMass n hn r f hf≤actualDegreeLowMass n hn s f hf:=by
  unfold actualDegreeLowMass
  rw [homogeneousSqMass_joint n hn,homogeneousSqMass_joint n hn]
  apply ENNReal.tsum_le_tsum;intro A
  simp_rw [actualPhysicalBallProjection_orbit n hn]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (actualJointBallProjection r (physicalJointSeq n f hf A))),
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (actualJointBallProjection s (physicalJointSeq n f hf A)))]
  exact ENNReal.ofReal_le_ofReal (jointBallMass_mono hr hrs _)

theorem actualTaggedDifference_zero (j:TaggedShiftKind) (g:Finset Site→ℂ) (hcard:∀ B,B.card≠0→g B=0):
    ∀ B,actualTaggedDifference j g B=0:=by
  intro B
  by_cases h:B.card=0
  · have he:B=∅:=Finset.card_eq_zero.mp h
    subst B
    cases j <;> simp [actualTaggedDifference,actualDiagonalCloudDifference,jointShiftCloud,actualForwardTaggedDifference,actualReverseTaggedDifference,
      actualForwardTaggedShift,actualReverseTaggedShift,verticalShiftCloud,horizontalShiftCloud,successorCloud,predecessorCloud,tyCloud,tyInvCloud]
  · exact actualTaggedDifference_card j 0 g hcard B h

#print axioms actualMomentumBall_mono
#print axioms actualDegreeLowMass_mono
#print axioms actualTaggedDifference_zero
end
end ASEPTwoPin
