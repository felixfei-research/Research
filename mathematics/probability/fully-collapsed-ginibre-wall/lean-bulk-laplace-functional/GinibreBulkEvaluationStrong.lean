import GinibreBulkEvaluationVectors

open MeasureTheory Filter Set Metric
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real

namespace GinibreWall
noncomputable section

set_option maxHeartbeats 1500000

lemma bulkFiniteProjection_selfadjoint (n : ℕ) (y₀ : ℝ) :
    (bulkPN n y₀ (bulkBandThreshold 2)).adjoint = bulkPN n y₀ (bulkBandThreshold 2) := by
  let P := bulkPN n y₀ (bulkBandThreshold 2)
  let b := (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  change ⟪P.adjoint g,f⟫_ℂ = ⟪P g,f⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left,← b.inner_map_map g (P f),
    ← b.inner_map_map (P g) f,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪bulkBN n y₀ g j,bulkBN n y₀ (P f) j⟫_ℂ =
    ⟪bulkBN n y₀ (P g) j,bulkBN n y₀ f j⟫_ℂ
  unfold P
  rw [bulk_actual_first_n_projection,bulk_actual_first_n_projection]
  by_cases h : j<n+1 <;> simp [h]

def bulkFiniteEval (n : ℕ) (y₀ u v : ℝ) : BulkL2 :=
  bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
    (bulkRawEvaluationVector n y₀ v)

def bulkFiniteAvg (n : ℕ) (y₀ u v δ : ℝ) (hδ : 0 < δ) : BulkL2 :=
  bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
    (bulkPN n y₀ (bulkBandThreshold 2) (bulkBoxMean v δ hδ))

theorem bulkFiniteEval_near_avg (n : ℕ) (y₀ u v δ : ℝ) (hδ : 0 < δ) :
    ‖bulkFiniteEval n y₀ u v - bulkFiniteAvg n y₀ u v δ hδ‖ ≤
      2*Real.exp (|u| * Real.sqrt 2)*Real.sqrt δ := by
  apply bulk_norm_le_of_all_pairing _ _ (by positivity)
  intro f
  let T := bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  let P := bulkPN n y₀ (bulkBandThreshold 2)
  let g := bulkFiniteSchwartz n y₀ (T f)
  unfold bulkFiniteEval bulkFiniteAvg
  rw [inner_sub_left,← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  change ‖⟪bulkRawEvaluationVector n y₀ v,T f⟫_ℂ -
    ⟪P (bulkBoxMean v δ hδ),T f⟫_ℂ‖ ≤ _
  unfold P
  rw [bulkRawEvaluationVector_apply,← bulkFiniteProjection_selfadjoint,
    ContinuousLinearMap.adjoint_inner_left,← bulkFiniteSchwartz_toLp]
  change ‖g v - ⟪bulkBoxMean v δ hδ,bulkSchwartzLp g⟫_ℂ‖ ≤ _
  refine (bulkBoxMean_diff g v δ hδ).trans ?_
  calc
    _ ≤ (2*‖bulkSchwartzLp g‖)*Real.sqrt δ :=
      mul_le_mul_of_nonneg_right (bulkFiniteDerivativeCore _ _ _) (Real.sqrt_nonneg _)
    _ ≤ (2*(Real.exp (|u| *Real.sqrt 2)*‖f‖))*Real.sqrt δ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold g
      rw [bulkFiniteSchwartz_toLp]
      exact (bulkDefFiniteCutoff_contracts _ _ _ _ _).trans (bulkFiniteTranslation_bound _ _ _ _ _ _ _)
    _ = _ := by ring

def bulkLimitAvg (y₀ u v δ : ℝ) (hδ : 0 < δ) : BulkL2 :=
  bulkLimitTranslationStar y₀ 2 (by norm_num) u
    (bulkDefLimitCutoff y₀ (bulkBandThreshold 2) (bulkBoxMean v δ hδ))

lemma bulkFiniteAvg_tendsto (y₀ u v δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => bulkFiniteAvg n y₀ u v δ hδ) atTop (𝓝 (bulkLimitAvg y₀ u v δ hδ)) := by
  let x := bulkBoxMean v δ hδ
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold 2)
  let Pn := fun n => bulkPN n y₀ (bulkBandThreshold 2)
  let Tn := fun n => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  let T := bulkLimitTranslationStar y₀ 2 (by norm_num) u
  have hx : Tendsto (fun n => Pn n x) atTop (𝓝 (P x)) :=
    bulk_actual_physical_band_projection_limit y₀ 2 (by norm_num) x
  have hT : Tendsto (fun n => Tn n (P x)) atTop (𝓝 (T (P x))) :=
    bulk_actual_translationStar_strong y₀ 2 (by norm_num) u (P x)
  have hzero : Tendsto (fun n => Tn n (Pn n x - P x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => bulkFiniteTranslationStar_bound _ _ _ _ _ _ _) ?_
    simpa using ((hx.sub (tendsto_const_nhds (x := P x))).norm.const_mul
      (Real.exp (|u| *Real.sqrt 2)))
  change Tendsto (fun n => Tn n (Pn n x)) atTop (𝓝 (T (P x)))
  simpa [map_sub] using hzero.add hT

theorem bulk_actual_finite_evaluations_strong (y₀ u v : ℝ) :
    ∃ E : BulkL2, Tendsto (fun n => bulkFiniteEval n y₀ u v) atTop (𝓝 E) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  let C := 2*Real.exp (|u| * Real.sqrt 2)
  have hc : 0 < C := by unfold C; positivity
  let δ := (ε/(4*C))^2
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : C*Real.sqrt δ = ε/4 := by
    unfold δ
    rw [Real.sqrt_sq (by positivity)]
    field_simp
  let A := bulkLimitAvg y₀ u v δ hd
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1
    (bulkFiniteAvg_tendsto y₀ u v δ hd) (ε/4) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  let M := bulkFiniteAvg m y₀ u v δ hd
  let Q := bulkFiniteAvg n y₀ u v δ hd
  have hM : dist (bulkFiniteEval m y₀ u v) M ≤ ε/4 := by
    rw [dist_eq_norm,← hsmall]
    exact bulkFiniteEval_near_avg m y₀ u v δ hd
  have hQ : dist Q (bulkFiniteEval n y₀ u v) ≤ ε/4 := by
    rw [dist_comm Q,dist_eq_norm,← hsmall]
    exact bulkFiniteEval_near_avg n y₀ u v δ hd
  have hMa : dist M A < ε/4 := hN m hm
  have hQa : dist A Q < ε/4 := (dist_comm A Q).trans_lt (hN n hn)
  linarith [dist_triangle (bulkFiniteEval m y₀ u v) M (bulkFiniteEval n y₀ u v),
    dist_triangle M A (bulkFiniteEval n y₀ u v), dist_triangle A Q (bulkFiniteEval n y₀ u v)]

#print axioms bulk_actual_finite_evaluations_strong

end
end GinibreWall
