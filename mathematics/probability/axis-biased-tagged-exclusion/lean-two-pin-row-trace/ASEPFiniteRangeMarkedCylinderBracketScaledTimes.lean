import ASEPGenericBlockRowGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedCylinderBracketScaledTimes (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (R:ℕ→ℝ) (hR0:∀n,0<R n) (hRt:Tendsto R atTop atTop) (t:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
    let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
    Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c| ∂μ) atTop (𝓝 0):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
  by_cases ht:t=0
  · subst t
    have he:∀n,(∫a,|(R n)⁻¹*B ((R n).toNNReal*0) a-(0:ℝ)*c| ∂μ)=0:=by
      intro n
      rw [←integral_zero (μ:=μ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
      simp [ha.1,B]
    change Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*0) a-(0:ℝ)*c| ∂μ) atTop (𝓝 0)
    simpa only [he] using (tendsto_const_nhds: Tendsto (fun n:ℕ=>(0:ℝ)) atTop (𝓝 0))
  have ht0:0<(t:ℝ):=by exact_mod_cast pos_iff_ne_zero.mpr ht
  have H:=(asepFiniteRangeMarkedWeightedCorrectedBracketScalingL1 D hD ρ hρ hρ1 p hp hpos k V g hg hR).comp (hRt.atTop_mul_const ht0)
  have he:∀n,(∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c| ∂μ)=
    (t:ℝ)*(∫a,|(R n*(t:ℝ))⁻¹*B ((R n*(t:ℝ)).toNNReal) a-c| ∂μ):=by
    intro n
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    have htime:(R n*(t:ℝ)).toNNReal=(R n).toNNReal*t:=by
      rw [Real.toNNReal_mul (hR0 n).le];simp
    rw [htime]
    have H:(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c=(t:ℝ)*((R n*(t:ℝ))⁻¹*B ((R n).toNNReal*t) a-c):=by field_simp [(hR0 n).ne',ht0.ne']
    change |(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c|=(t:ℝ)*|(R n*(t:ℝ))⁻¹*B ((R n).toNNReal*t) a-c|
    rw [H,abs_mul,abs_of_nonneg (show 0≤(t:ℝ) from t.2)]
  change Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c| ∂μ) atTop (𝓝 0)
  simpa only [he,Function.comp_def,mul_zero] using H.const_mul (t:ℝ)

#print axioms asepFiniteRangeMarkedCylinderBracketScaledTimes
end
end ASEPTwoPin
