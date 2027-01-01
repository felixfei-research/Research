import RobinMassAbsolute
import RobinEnergyBilinear
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

def absStep (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
theorem absStep_pos (n : ℕ) : 0<absStep n := by unfold absStep;positivity
theorem absStep_zero : Tendsto absStep atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem robin_actual_absolute (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β)
    (x : RobinEnergySpace K β) :
    ∃ y : RobinEnergySpace K β, ‖y‖≤‖x‖ ∧
      robinEnergyMass K β y=absLp (BulkMeasure K.region.carrier) (robinEnergyMass K β x) := by
  let u := (robinEnergyEquiv K β).symm x
  obtain ⟨f,hf,hlim⟩:=H1_smooth_dense_sequence K.region u
  let U (n : ℕ) := H1SmoothValue K.region (f n) (hf n)
  let V (n : ℕ) := H1SmoothValue K.region (robinSmoothAbs (absStep n) ∘ f n)
    ((robin_smoothAbs_diff (absStep_pos n)).comp (hf n))
  let A (n : ℕ) := robinEnergyEquiv K β (U n)
  let B (n : ℕ) := robinEnergyEquiv K β (V n)
  have hA : Tendsto A atTop (𝓝 x) := by
    have H := (robinEnergyEquiv K β).continuous.continuousAt.tendsto.comp hlim
    simpa [A,U,u] using H
  have hN (n : ℕ) : ‖B n‖≤‖A n‖ := by
    change ‖robinEnergyEmbedding K β (V n)‖≤‖robinEnergyEmbedding K β (U n)‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [robinEnergy_norm K hβ,robinEnergy_norm K hβ]
    obtain ⟨_,hm,hg,ht⟩ := robin_smoothAbs_graph_bounds K (absStep_pos n) (f n) (hf n)
    apply add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hm 2)
      (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hβ
  have hMassA : Tendsto (fun n=>robinEnergyMass K β (A n)) atTop (𝓝 (robinEnergyMass K β x)) :=
    (robinEnergyMass K β).continuous.continuousAt.tendsto.comp hA
  have hAbs := absLp_tendsto _ hMassA
  let m := absLp (BulkMeasure K.region.carrier) (robinEnergyMass K β x)
  let o : BulkL2 K.region.carrier := (memLp_const (1:ℝ)).toLp (fun _=>1)
  have hD (n : ℕ) : ‖robinEnergyMass K β (B n)-absLp _ (robinEnergyMass K β (A n))‖≤absStep n*‖o‖ := by
    change ‖H1Mass K.region ((robinEnergyEquiv K β).symm (robinEnergyEquiv K β (V n)))-
      absLp _ (H1Mass K.region ((robinEnergyEquiv K β).symm (robinEnergyEquiv K β (U n))))‖≤_
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    exact smooth_abs_mass_distance K (absStep_pos n) (f n) (hf n)
  have hMB : Tendsto (fun n=>robinEnergyMass K β (B n)) atTop (𝓝 m) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h0 : Tendsto (fun n=>absStep n*‖o‖) atTop (𝓝 0) := by simpa using absStep_zero.mul_const ‖o‖
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hAbs
    have H := h0.add h1
    simp only [zero_add] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>norm_nonneg _)
    intro n
    exact (norm_sub_le_norm_sub_add_norm_sub _ (absLp _ (robinEnergyMass K β (A n))) _).trans
      (add_le_add_right (hD n) _)
  obtain ⟨N,hN'⟩:=Metric.tendsto_atTop.mp hA 1 (by norm_num)
  have hbound (n : ℕ) : ‖B (n+N)‖≤‖x‖+1 :=
    (hN _).trans ((norm_le_norm_sub_add _ _).trans (by
      have H := hN' (n+N) (by omega)
      rw [dist_eq_norm] at H
      linarith))
  obtain ⟨y,φ,hφ,hy,hw⟩ := endo_hilbert_weak_subseq (fun n=>B (n+N)) (‖x‖+1) hbound
  have htidx : Tendsto (fun n=>φ n+N) atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_right (φ n) N) hφ.tendsto_atTop
  have hA' := hA.comp htidx
  have Hinner := hw (innerSL ℝ y)
  have hle : ‖y‖^2≤‖y‖*‖x‖ := by
    have H0 : Tendsto (fun n=>⟪y.val,(B (φ n+N)).val⟫_ℝ) atTop (𝓝 (‖y‖^2)) := by
      change Tendsto (fun n=>(innerSL ℝ y) (B (φ n+N))) atTop (𝓝 (‖y.val‖^2))
      rw [←real_inner_self_eq_norm_sq]
      exact Hinner
    apply le_of_tendsto_of_tendsto H0 ((hA'.norm).const_mul ‖y‖)
    filter_upwards with n
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))
  have hyN : ‖y‖≤‖x‖ := by
    by_cases h : ‖y‖=0
    · rw [h]; positivity
    · have hp : 0<‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h)
      apply le_of_mul_le_mul_left _ hp
      simpa only [pow_two] using hle
  have hM := hMB.comp htidx
  let L := innerSL ℝ (robinEnergyMass K β y-m)
  have hW := hw (L.comp (robinEnergyMass K β))
  have hStrong := L.continuous.continuousAt.tendsto.comp hM
  have heq := tendsto_nhds_unique hW hStrong
  have hz : L (robinEnergyMass K β y-m)=0 := by rw [map_sub];exact sub_eq_zero.mpr heq
  change ⟪robinEnergyMass K β y-m,robinEnergyMass K β y-m⟫_ℝ=0 at hz
  rw [real_inner_self_eq_norm_sq] at hz
  exact ⟨y,hyN,sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hz))⟩

#print axioms robin_actual_absolute
end RobinFull
