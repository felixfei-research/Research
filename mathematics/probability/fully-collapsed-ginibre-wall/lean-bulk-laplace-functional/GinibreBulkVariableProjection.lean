import GinibreBulkProjectionExact

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace GinibreWall

lemma bulkFiniteCutoff_norm_mono (n : ℕ) (y₀ c d : ℝ) (h : c ≤ d) (f : BulkL2) :
    ‖bulkPN n y₀ d f‖ ≤ ‖bulkPN n y₀ c f‖ := by
  rw [← (bulkBN n y₀).norm_map (bulkPN n y₀ d f), ← (bulkBN n y₀).norm_map (bulkPN n y₀ c f)]
  apply bulkCutoff_seq_norm_mono
  intro j
  unfold bulkBN bulkPN
  rw [bulkDefFiniteCutoff_coeff,bulkDefFiniteCutoff_coeff]
  simp only [bulkThresholdFn]
  by_cases hj : d < bulkFinR (bulkN n) j
  · simp [hj,h.trans_lt hj]
  · simp [hj]

lemma bulkFiniteCutoff_comp_norm_mono (n : ℕ) (y₀ c d : ℝ) (h : c ≤ d) (f : BulkL2) :
    ‖(bulkOne-bulkPN n y₀ c) f‖ ≤ ‖(bulkOne-bulkPN n y₀ d) f‖ := by
  rw [← (bulkBN n y₀).norm_map ((bulkOne-bulkPN n y₀ c) f),
    ← (bulkBN n y₀).norm_map ((bulkOne-bulkPN n y₀ d) f)]
  apply bulkCutoff_seq_norm_mono
  intro j
  unfold bulkBN bulkPN
  simp only [ContinuousLinearMap.sub_apply,bulkOne,ContinuousLinearMap.id_apply,
    map_sub,lp.coeFn_sub,Pi.sub_apply,bulkDefFiniteCutoff_coeff,bulkThresholdFn]
  by_cases hj : c < bulkFinR (bulkN n) j
  · simp [hj]
  · have hj' : ¬d < bulkFinR (bulkN n) j := fun hd => hj (h.trans_lt hd)
    simp [hj,hj']

theorem bulk_actual_variable_projection_limit (y₀ c : ℝ) (hc : 0 < c) (hc' : c < 1)
    (cₙ : ℕ → ℝ) (hcn : Tendsto cₙ atTop (𝓝 c)) (f : BulkL2) :
    Tendsto (fun n => bulkPN n y₀ (cₙ n) f) atTop (𝓝 (bulkDefLimitCutoff y₀ c f)) := by
  let S := {g : BulkL2 | ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ δ ≤ 1-c ∧
    ∃ f : BulkL2, bulkFreqSeparate y₀ c δ f = g}
  have hS : Dense S := by
    intro x
    let δ := min c (1-c)
    have hδ : 0 < δ := lt_min hc (by linarith)
    apply mem_closure_of_tendsto (bulkFreqSeparate_tendsto y₀ c δ hc hδ x)
    filter_upwards [] with n
    have hdle : δ / ((n:ℝ)+1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ) by positivity, hδ.le]
    exact ⟨δ/((n:ℝ)+1), by positivity, hdle.trans (min_le_left _ _),
      hdle.trans (min_le_right _ _), x, rfl⟩
  refine bulk_strong_of_dense_contractions (fun n => bulkPN n y₀ (cₙ n)) (bulkDefLimitCutoff y₀ c)
    (fun n => bulkDefFiniteCutoff_contracts _ _ _ _) (bulkDefLimitCutoff_contracts _ _) S hS ?_ f
  rintro g ⟨δ,hδ,hd1,hd2,x,rfl⟩
  let hi := bulkFreqCut (bulkFreqHi y₀ c δ) (bulkFreqHi_meas y₀ c δ) x
  let lo := bulkFreqCut (bulkFreqLo y₀ c δ) (bulkFreqLo_meas y₀ c δ) x
  have h1 : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary hi p ≠ 0 →
      (c+δ/2)+δ/2 ≤ bulkLimR y₀ p := by
    filter_upwards [bulkFreqCut_ae _ (bulkFreqHi_meas y₀ c δ) x] with p hp hne
    by_cases hh : p ∈ bulkFreqHi y₀ c δ
    · linarith [show c+δ ≤ bulkLimR y₀ p from hh]
    · exact False.elim (hne (hp.trans (by simp [hh])))
  have h2 : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary lo p ≠ 0 →
      bulkLimR y₀ p ≤ (c-δ/2)-δ/2 := by
    filter_upwards [bulkFreqCut_ae _ (bulkFreqLo_meas y₀ c δ) x] with p hp hne
    by_cases hh : p ∈ bulkFreqLo y₀ c δ
    · linarith [show bulkLimR y₀ p ≤ c-δ from hh]
    · exact False.elim (hne (hp.trans (by simp [hh])))
  have hhi := bulkCutoff_high_support y₀ (c+δ/2) (δ/2) (by linarith) (by positivity) (by linarith) hi h1
  have hlo := bulkCutoff_low_support y₀ (c-δ/2) (δ/2) (by linarith) (by positivity) (by linarith) lo h2
  have eh := (tendsto_order.1 hcn).2 (c+δ/2) (by linarith)
  have el := (tendsto_order.1 hcn).1 (c-δ/2) (by linarith)
  have hhi' : Tendsto (fun n => (bulkOne - bulkPN n y₀ (cₙ n)) hi) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ (by simpa using hhi.norm)
    filter_upwards [eh] with n hn
    exact bulkFiniteCutoff_comp_norm_mono n y₀ _ _ hn.le hi
  have hlo' : Tendsto (fun n => bulkPN n y₀ (cₙ n) lo) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ (by simpa using hlo.norm)
    filter_upwards [el] with n hn
    exact bulkFiniteCutoff_norm_mono n y₀ _ _ hn.le lo
  have hh : Tendsto (fun n => bulkPN n y₀ (cₙ n) hi) atTop (𝓝 hi) := by
    simpa [ContinuousLinearMap.sub_apply,bulkOne] using (tendsto_const_nhds (x := hi)).sub hhi'
  change Tendsto (fun n => bulkPN n y₀ (cₙ n) (hi+lo)) atTop
    (𝓝 (bulkDefLimitCutoff y₀ c (hi+lo)))
  simp_rw [map_add]
  rw [bulkDefLimitCutoff_high_freq y₀ c δ hδ x,bulkDefLimitCutoff_low_freq y₀ c δ hδ x,add_zero]
  simpa using hh.add hlo'

#print axioms bulk_actual_variable_projection_limit

end GinibreWall
