import ASEP1DRankCompletedBracketPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem rankCompletedBracket_L1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q))
    (B:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hB:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t,B t a=lineL1TimeIntegral true S Q t a)
    (T:NNReal):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let C:=fun n=>markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) T
    ∃hBT:MemLp (B T) 1 μ,∃hCT:∀n,MemLp (C n) 1 μ,
      Tendsto (fun n=>(hCT n).toLp (C n)) atTop (𝓝 (hBT.toLp (B T)))∧
      ∀n,(∫a,|C n a-B T a|∂μ)≤(T:ℝ)*‖rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2-Q‖:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:=fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  let G:=fun n=>rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  let C:=fun n=>markedLineCylinderAdaptedIntegral S (G n) T
  have hQI:Integrable Q (palmMeasure ρ hρ hρ1):=memLp_one_iff_integrable.mp (Lp.memLp Q)
  have hQM:Measurable (Q:(ℤ→Bool)→ℝ):=(Lp.stronglyMeasurable Q).measurable
  have hBT:Integrable (B T) μ:=by
    apply ((lineStationaryL1_integral_mean true S hS ρ hρ hρ1 p hp hpos Q hQM hQI 0 T (zero_le _)).1).congr
    filter_upwards [hB] with a ha
    exact (ha T).symm
  have hCT:∀n,Integrable (C n) μ:=by
    intro n
    apply (lineCylinderInterval_integrable true S ρ hρ hρ1 p hp (G n) 0 T (zero_le _)).congr
    filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp (G n)] with a ha
    exact (ha T).symm
  have hD:∀n,(∫a,|C n a-B T a|∂μ)≤(T:ℝ)*‖A n-Q‖:=by
    intro n
    have H:=rankCorrectedLimitIntegral_distance S hS ρ hρ hρ1 p hp hpos (R n) L (hR n).1 hL hZ (F n) (hR n).2 Q T
    let W:=lineL1TimeIntegral true S (fun η=>|(G n).1 η-Q η|) T
    have hW:Integrable W μ:=H.1
    have hN:(∫a,W a∂μ)=(T:ℝ)*‖A n-Q‖:=H.2.1
    rw [←hN]
    apply integral_mono_ae ((hCT n).sub hBT).abs hW
    filter_upwards [H.2.2,hB] with a ha hb
    change |C n a-B T a|≤W a
    rw [hb T]
    exact ha T le_rfl
  let hB1:=memLp_one_iff_integrable.mpr hBT
  let hC1:=fun n=>memLp_one_iff_integrable.mpr (hCT n)
  refine ⟨hB1,hC1,?_,hD⟩
  have hNorm:Tendsto (fun n=>(T:ℝ)*‖A n-Q‖) atTop (𝓝 0):=by simpa using ((hQ.sub (tendsto_const_nhds (x:=Q))).norm.const_mul (T:ℝ))
  rw [Metric.tendsto_nhds] at hNorm ⊢
  intro ε hε
  filter_upwards [hNorm ε hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hn
  rw [dist_eq_norm,←MemLp.toLp_sub,actualPalmRealLpOneIntegral]
  exact (hD n).trans_lt hn
#print axioms rankCompletedBracket_L1
end
end ASEP1D
