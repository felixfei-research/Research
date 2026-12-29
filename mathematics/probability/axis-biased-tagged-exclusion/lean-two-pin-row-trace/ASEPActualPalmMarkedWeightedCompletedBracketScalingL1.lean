import ASEPActualPalmMarkedWeightedBracketScalingL1Helper
import ASEPActualPalmMarkedWeightedCompletedBracketUniformL1
import ASEPActualPalmMarkedWeightedCorrectedBracketScaling
import ASEPActualPalmMarkedBracketScalingL1Helper
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmMarkedWeightedCompletedBracketScalingL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (B:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hB:∀t,∃hB:MemLp (B t) 1 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _))):
    Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-‖actualPalmWeightedRawTagArrowField ρ p k+u‖^2|
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let q:=fun n=>G (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))
  let A:=actualPalmWeightedRawTagArrowField ρ p k
  let c:=‖A+u‖^2
  let cN:=fun n=>‖A+q n‖^2
  let C:=fun n=>actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k (V n) (g n)
  have hC:Tendsto cN atTop (𝓝 c):=(tendsto_const_nhds.add hU).norm.pow 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,HN⟩:=actualPalmMarkedWeightedCompletedBracketUniformL1 ρ hρ hρ1 p hp hpos k V g hg hR u hU B hB (ε/4) (by positivity)
  obtain ⟨K,HK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hC (ε/4) (by positivity))
  let n:=max N K
  have hcn:|cN n-c|<ε/4:=by rw [←Real.dist_eq];exact HK n (le_max_right _ _)
  have hFin:=actualPalmMarkedWeightedCorrectedBracketScalingL1 ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n)
  filter_upwards [hFin.eventually (eventually_lt_nhds (show 0<ε/4 by positivity)),eventually_gt_atTop (0:ℝ)] with T hT hPos
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun a=>abs_nonneg _)]
  change (∫a,|T⁻¹*B T.toNNReal a-c| ∂μ)<ε
  let t:=T.toNNReal
  have ht:(t:ℝ)=T:=Real.coe_toNNReal T hPos.le
  have hUi:=HN n (le_max_left _ _) t
  have hBi:Integrable (B t) μ:=memLp_one_iff_integrable.mp (hB t).choose
  have hCi:Integrable (C n t) μ:=(actualPalmMarkedWeightedCorrectedBracketIntegrableMean ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t).1
  have h1:Integrable (fun a=>T⁻¹*|C n t a-B t a|) μ:=(hCi.sub hBi).abs.const_mul _
  have h2:Integrable (fun a=>|T⁻¹*C n t a-cN n|) μ:=((hCi.const_mul _).sub (integrable_const _)).abs
  have h3:Integrable (fun _ :ActualPalmMarkedRealTimePath=>|cN n-c|) μ:=integrable_const _
  have hL:Integrable (fun a=>|T⁻¹*B t a-c|) μ:=((hBi.const_mul _).sub (integrable_const _)).abs
  have hBound:(∫a,|T⁻¹*B t a-c| ∂μ)≤∫a,T⁻¹*|C n t a-B t a|+|T⁻¹*C n t a-cN n|+|cN n-c| ∂μ:=by
    apply integral_mono hL ((h1.add h2).add h3)
    intro a
    change |T⁻¹*B t a-c|≤T⁻¹*|C n t a-B t a|+|T⁻¹*C n t a-cN n|+|cN n-c|
    have H:=abs_add_le (T⁻¹*(B t a-C n t a)+(T⁻¹*C n t a-cN n)) (cN n-c)
    have H2:=abs_add_le (T⁻¹*(B t a-C n t a)) (T⁻¹*C n t a-cN n)
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hPos.le),abs_sub_comm (B t a)] at H2
    have he:T⁻¹*(B t a-C n t a)+(T⁻¹*C n t a-cN n)+(cN n-c)=T⁻¹*B t a-c:=by ring
    rw [he] at H
    linarith
  have h12:Integrable (fun a=>T⁻¹*|C n t a-B t a|+|T⁻¹*C n t a-cN n|) μ:=h1.add h2
  rw [integral_add h12 h3,integral_add h1 h2,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at hBound
  change (∫a,|T⁻¹*C n t a-cN n| ∂μ)<ε/4 at hT
  have hU':T⁻¹*(∫a,|C n t a-B t a| ∂μ)≤ε/4:=by
    calc
      _≤T⁻¹*((t:ℝ)*(ε/4)):=mul_le_mul_of_nonneg_left hUi (inv_nonneg.mpr hPos.le)
      _=ε/4:=by rw [ht,←mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul]
  change (∫a,|T⁻¹*B t a-c| ∂μ)<ε
  linarith
#print axioms actualPalmMarkedWeightedCompletedBracketScalingL1
end
end ASEPTwoPin
