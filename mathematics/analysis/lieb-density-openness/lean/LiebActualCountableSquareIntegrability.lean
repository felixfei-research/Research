import LiebActualHarrimanPhysicalFiniteFiller

/-! Actual countable energy budgets imply almost-everywhere
summability of the literal pointwise squared determinant/jet
families. Tonelli and finite total integral supply this, rather
than assuming pointwise ℓ² membership. -/
set_option maxHeartbeats 2900000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing

theorem actual_countable_square_summable_ae
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (v : ℕ→Q→ℝ)
    (hI : ∀ k,Integrable (fun x=>(v k x)^2) μ)
    (hS : Summable (fun k=>∫ x,(v k x)^2 ∂μ)) :
    (∀ᵐ x ∂μ,Summable (fun k=>(v k x)^2)) ∧
    Integrable (fun x=>∑' k,(v k x)^2) μ ∧
    (∫ x,∑' k,(v k x)^2 ∂μ)=∑' k,∫ x,(v k x)^2 ∂μ := by
  let A (k : ℕ) := ∫ x,(v k x)^2 ∂μ
  let F (x : Q) : ℝ≥0∞ := ∑' k,ENNReal.ofReal ((v k x)^2)
  have hA (k) : 0≤A k := integral_nonneg fun _=>sq_nonneg _
  have hFm : AEMeasurable F μ := AEMeasurable.ennreal_tsum fun k=>(hI k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hFL : (∫⁻ x,F x ∂μ)=ENNReal.ofReal (∑' k,A k) := by
    unfold F
    rw [lintegral_tsum (fun k=>(hI k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    simp_rw [←ofReal_integral_eq_lintegral_ofReal (hI _) (Filter.Eventually.of_forall fun x=>sq_nonneg _)]
    rw [←ENNReal.ofReal_tsum_of_nonneg hA hS]
  have hFin : ∀ᵐ x ∂μ,F x<⊤ := ae_lt_top' hFm (by rw [hFL]; exact ENNReal.ofReal_ne_top)
  have hPoint : ∀ᵐ x ∂μ,Summable (fun k=>(v k x)^2) := by
    filter_upwards [hFin] with x hx
    have h := ENNReal.summable_toReal hx.ne
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have h := actual_countable_square_partial_trace μ v A (∑' k,A k) (tsum_nonneg hA)
    hI hA (fun _=>rfl) hS rfl hPoint
  simp_rw [Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)] at h
  exact ⟨hPoint,h.1,h.2⟩

theorem actual_countable_cross_summable
    (v w : ℕ→ℝ) (hv : Summable (fun k=>(v k)^2)) (hw : Summable (fun k=>(w k)^2)) :
    Summable (fun k=>v k*w k) := by
  apply Summable.of_norm
  apply ((hv.add hw).mul_left (1/2:ℝ)).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  rw [Real.norm_eq_abs,abs_mul]
  have h := sq_nonneg (|v k|-|w k|)
  rw [sub_sq,sq_abs,sq_abs] at h
  change |v k| * |w k|≤(1/2:ℝ)*((v k)^2+(w k)^2)
  nlinarith only [h]

theorem actual_countable_square_head_limit (v : ℕ→ℝ) (hv : Summable (fun k=>(v k)^2)) :
    Tendsto (fun n=>Real.sqrt (∑ k∈Finset.range n,(v k)^2)) atTop
      (𝓝 (Real.sqrt (∑' k,(v k)^2))) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp hv.hasSum.tendsto_sum_nat

theorem actual_countable_cross_head_limit
    (v w : ℕ→ℝ) (hv : Summable (fun k=>(v k)^2)) (hw : Summable (fun k=>(w k)^2)) :
    Tendsto (fun n=>(∑ k∈Finset.range n,v k*w k)/Real.sqrt (∑ k∈Finset.range n,(v k)^2))
      atTop (𝓝 ((∑' k,v k*w k)/Real.sqrt (∑' k,(v k)^2))) := by
  by_cases hz : (∑' k,(v k)^2)=0
  · have hZero (k : ℕ) : v k=0 := by
      have h := hv.le_tsum k (fun _ _=>sq_nonneg _)
      rw [hz] at h
      exact (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    simp [hZero]
  · exact (actual_countable_cross_summable v w hv hw).hasSum.tendsto_sum_nat.div
      (actual_countable_square_head_limit v hv) (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (tsum_nonneg fun _=>sq_nonneg _) (Ne.symm hz)))

theorem actual_countable_cross_head_sq_bound
    (v w : ℕ→ℝ) (hw : Summable (fun k=>(w k)^2)) (n : ℕ) :
    ((∑ k∈Finset.range n,v k*w k)/Real.sqrt (∑ k∈Finset.range n,(v k)^2))^2≤
      ∑' k,(w k)^2 := by
  let A := ∑ k∈Finset.range n,(v k)^2
  let B := ∑ k∈Finset.range n,(w k)^2
  let C := ∑ k∈Finset.range n,v k*w k
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hB : B≤∑' k,(w k)^2 := hw.sum_le_tsum _ (fun k _=>sq_nonneg _)
  change (C/Real.sqrt A)^2≤_
  by_cases h:A=0
  · simp [h,tsum_nonneg fun _=>sq_nonneg _]
  · rw [div_pow,Real.sq_sqrt hA]
    have hCS : C^2≤A*B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hPos : 0<A := lt_of_le_of_ne hA (Ne.symm h)
    exact ((div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using hCS)).trans hB

#print axioms actual_countable_square_summable_ae
#print axioms actual_countable_cross_summable
#print axioms actual_countable_square_head_limit
#print axioms actual_countable_cross_head_limit
#print axioms actual_countable_cross_head_sq_bound
end LiebFiniteSpinSewing
