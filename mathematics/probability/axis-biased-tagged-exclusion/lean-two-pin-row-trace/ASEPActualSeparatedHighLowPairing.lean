import ASEPActualSeparatedCommonPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualSeparatedHighLowCommonPairing (m:ℕ) (hm:0<m) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1/4)
    (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let H:=actualPhysicalHighProjection m hm (√δ) f hf
    let F:=freeTupleSpectrum (actualFreeTupleSeq m H (actualPhysicalHighProjectionL2 m hm (√δ) f hf))
    let u:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let G:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a (actualPhysicalBallL2 (m+1) (by omega) δ g hg)))
    ENNReal.ofReal (‖inner ℂ G (parentDriftLp m ρ v F)‖^2)≤
      ENNReal.ofReal ((driftSpeed ρ v)^2)*(32*(m:ℝ≥0∞))*complexExchangeEnergy m f*
      (((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (80*δ*Real.log (2+((m+1:ℕ):ℝ)/δ))*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro H F u G
  have hδle:δ≤1:=by linarith
  have hs:2*δ≤√δ:=by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hδ.le]
    nlinarith [mul_nonneg hδ.le (show 0≤1/4-δ by linarith)]
  have hhigh:∀ᵐ z:FreeTupleTorus m ∂volume,physicalMomentumRadius (freeTotalMomentum z)<2*δ→F z=0:=by
    filter_upwards [actualFreeHighSupport m hm (√δ) f hf] with z hz h
    exact hz (h.trans_le hs)
  apply (actualSeparatedCommonPairing m δ hδ hδle ρ v a F g hg hE hhigh).trans
  have hmass: (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (‖F z‖^2))≤
      (32*(m:ℝ≥0∞))*complexExchangeEnergy m f/ENNReal.ofReal δ:=by
    have he:=actualFreeSpectrumMass m H (actualPhysicalHighProjectionL2 m hm (√δ) f hf)
    change (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (‖F z‖^2))=homogeneousSqMass m H at he
    rw [he]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hδ)) (Or.inl ENNReal.ofReal_ne_top)).2
    rw [mul_comm]
    have h:=actualHighProjectionMassBound m hm (√δ) (Real.sqrt_pos.mpr hδ) f hf
    rw [Real.sq_sqrt hδ.le] at h
    exact h
  apply le_trans (mul_le_mul_right' (mul_le_mul_left' hmass _) _)
  let D:=ENNReal.ofReal δ
  let E:=(32*(m:ℝ≥0∞))*complexExchangeEnergy m f
  let W:=ENNReal.ofReal (80*δ*Real.log (2+((m+1:ℕ):ℝ)/δ))
  let C:=((m+1:ℕ):ℝ≥0∞)
  let Q:=(36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g
  let S:=ENNReal.ofReal ((driftSpeed ρ v)^2)
  have hW:ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ))=D*W:=by
    unfold D W
    rw [←ENNReal.ofReal_mul hδ.le]
    congr 1;ring
  rw [hW]
  change S*(E/D)*(C*(D*W)*Q)≤S*(32*(m:ℝ≥0∞))*complexExchangeEnergy m f*(C*W*Q)
  have he:S*(E/D)*(C*(D*W)*Q)=S*(D*(E/D))*(C*W*Q):=by ac_rfl
  rw [he,ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr hδ) ENNReal.ofReal_ne_top]
  unfold E
  simpa only [mul_assoc] using (le_refl (S*(32*(m:ℝ≥0∞))*complexExchangeEnergy m f*(C*W*Q)))

#print axioms actualSeparatedHighLowCommonPairing
end
end ASEPTwoPin
