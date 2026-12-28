import ASEPActualProjectedCloudTranslate
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualLowParentPinnedTranslationMass_neg (m:ℕ) (hm:0<m) (a:Site) (j:Fin 2) (δ:ℝ) (hδ:0<δ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let H:=pinSlice a g
    let hH:=pinSlice_l2 g a hg
    let V:=actualDiagonalCloudDifference (-(Pi.single j 1)) H
    let hV:=actualDiagonalCloudDifference_l2 (-(Pi.single j 1)) H hH
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ V hV)≤
      ENNReal.ofReal (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*
        ((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro H hH V hV
  let S:=freeTupleSpectrum (actualFreeTupleSeq m H hH)
  let C:ℝ:=144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2
  have hC:0≤C:=by unfold C;positivity
  rw [←actualFreeSpectrumMass m _ (actualPhysicalBallL2 m hm δ V hV)]
  apply le_trans _ (mul_le_mul_left' (actualPinGreenWeightedIntegral m a g hg hE) (ENNReal.ofReal C))
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [actualFreeBallExactMultiplier m hm δ V hV,actualFreeDiagonalCloudDifferenceSpectrum m (-(Pi.single j 1)) H hH] with z h1 h2
  change ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq m (actualPhysicalBallProjection m hm δ V hV) (actualPhysicalBallL2 m hm δ V hV)) z‖^2)≤
    ENNReal.ofReal C*ENNReal.ofReal (parentGreenScale z*‖S z‖^2)
  rw [h1]
  split_ifs with hz
  · change (freeTupleSpectrum (actualFreeTupleSeq m V hV)) z=(mFourier (freeDiagonalIndex (-(Pi.single j 1))) z-1)*S z at h2
    rw [h2,norm_mul,mul_pow,←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hshift:‖mFourier (freeDiagonalIndex (n:=m) (-(Pi.single j 1))) z-1‖≤physicalMomentumRadius (freeTotalMomentum z):=by
      rw [show freeDiagonalIndex (n:=m) (-(Pi.single j 1))= -freeDiagonalIndex (Pi.single j 1) by funext i;rfl,mFourier_neg,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj,parentAxisDifferenceModulus]
      have h:=actualHalfShift_axis_le (freeTotalMomentum z) j
      unfold parentHalfShift
      linarith
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hshift).trans (actualLowParentRadiusGreen δ hδ z hz)
  · simp
#print axioms actualLowParentPinnedTranslationMass_neg
end
end ASEPTwoPin
