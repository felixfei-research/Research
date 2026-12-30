import ASEP1DRankCorrectedCoefficientL1Limit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem rankCorrectedCoefficientL1_limitNonnegative (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,0≤Q η:=by
  let μ:=palmMeasure ρ hρ hρ1
  let A:=fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  haveI:Fact (1≤(1:ℝ≥0∞)):=⟨le_rfl⟩
  obtain ⟨r,hr,hlim⟩:=(tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have hN:∀ᵐη∂μ,∀n,0≤A n η:=by
    rw [ae_all_iff]
    intro n
    have H:∀ᵐη∂μ,A n η=rankCorrectedLineCoefficient S p (R n) L (F n).1 η:=by
      unfold A rankCorrectedCoefficientL1
      exact MemLp.coeFn_toLp _
    filter_upwards [H] with η hη
    rw [hη];exact rankCorrectedLineCoefficient_nonneg S p hp (R n) L (F n).1 η
  filter_upwards [hlim,hN] with η hη hn
  exact ge_of_tendsto' (f:=fun n:ℕ=>A (r n) η) hη (fun n=>hn (r n))
theorem rankCorrectedCoefficientL1_limitMean (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (j:LineJumpL2 ρ hρ hρ1 S) (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)):
    (∫η,Q η∂palmMeasure ρ hρ hρ1)=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2:=by
  have hN:=rankCorrectedCoefficientL1_limitNonnegative S hS ρ hρ hρ1 p hp L hL hZ F R hR Q hQ
  rw [←rankCorrectedCoefficientL1_limitNorm S hS ρ hρ hρ1 p hp L hL hZ F R hR j hJ Q hQ]
  have H:‖Q‖=∫η,|Q η|∂palmMeasure ρ hρ hρ1:=by
    have H:=actualPalmRealLpOneIntegral (palmMeasure ρ hρ hρ1) Q (Lp.memLp Q)
    rwa [Lp.toLp_coeFn Q (Lp.memLp Q)] at H
  rw [H]
  exact integral_congr_ae (hN.mono fun η hη=>(abs_of_nonneg hη).symm)
#print axioms rankCorrectedCoefficientL1_limitNonnegative
#print axioms rankCorrectedCoefficientL1_limitMean
end
end ASEP1D
