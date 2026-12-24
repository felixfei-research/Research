import LiebActualFillerLocalization

/-! Countable square-norm filler: exact Tonelli for the true nonnegative
partial trace, and signed chamber gluing preserves the density whenever
the common chamber wall zero has been established. The Sobolev trace
isometry itself is separate. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_countable_square_partial_trace
    {ι Z : Type*} [Countable ι] [MeasurableSpace Z] (μ : Measure Z)
    (D : ι→Z→ℝ) (A : ι→ℝ) (S : ℝ) (hS : 0≤S)
    (hI : ∀ j,Integrable (fun z=>(D j z)^2) μ)
    (hA : ∀ j,0≤A j)
    (hMarg : ∀ j,(∫ z,(D j z)^2 ∂μ)=A j)
    (hAsum : Summable A) (hsum : (∑' j,A j)=S)
    (hPoint : ∀ᵐ z ∂μ,Summable (fun j=>(D j z)^2)) :
    Integrable (fun z=>(Real.sqrt (∑' j,(D j z)^2))^2) μ ∧
      (∫ z,(Real.sqrt (∑' j,(D j z)^2))^2 ∂μ)=S := by
  let F (z : Z) : ℝ≥0∞ := ∑' j,ENNReal.ofReal ((D j z)^2)
  have hFm : AEMeasurable F μ :=
    AEMeasurable.ennreal_tsum fun j=> (hI j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hFL : (∫⁻ z,F z ∂μ)=ENNReal.ofReal S := by
    unfold F
    rw [lintegral_tsum (fun j=>(hI j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    simp_rw [←ofReal_integral_eq_lintegral_ofReal (hI _) (Filter.Eventually.of_forall fun z=>sq_nonneg _),hMarg]
    rw [←ENNReal.ofReal_tsum_of_nonneg hA hAsum,hsum]
  have hEq : (fun z=>(Real.sqrt (∑' j,(D j z)^2))^2)=ᵐ[μ] fun z=>(F z).toReal := by
    filter_upwards [hPoint] with z hz
    unfold F
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hz,
      ENNReal.toReal_ofReal (tsum_nonneg fun _=>sq_nonneg _),Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)]
  have hInt : Integrable (fun z=>(F z).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hFm (by rw [hFL]; exact ENNReal.ofReal_ne_top)
  refine ⟨hInt.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_toReal hFm, hFL,ENNReal.toReal_ofReal hS]
  filter_upwards [hPoint] with z hz
  unfold F
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hz]
  exact ENNReal.ofReal_lt_top

theorem actual_countable_partition_marginal
    {ι Z : Type*} [Countable ι] [MeasurableSpace Z] (μ : Measure Z)
    (D : ι→Z→ℝ) (η : ι→ℝ) (w N : ℝ) (hN : 0<N)
    (hI : ∀ j,Integrable (fun z=>(D j z)^2) μ)
    (hMarg : ∀ j,N*(∫ z,(D j z)^2 ∂μ)=(η j*w)^2)
    (hη : Summable (fun j=>(η j)^2)) (hSquarePartition : (∑' j,(η j)^2)=1)
    (hPoint : ∀ᵐ z ∂μ,Summable (fun j=>(D j z)^2))
    (χ : Z→ℝ) (hSign : ∀ᵐ z ∂μ,χ z^2=1 ∨ (∑' j,(D j z)^2)=0) :
    Integrable (fun z=>(χ z*Real.sqrt (∑' j,(D j z)^2))^2) μ ∧
      N*(∫ z,(χ z*Real.sqrt (∑' j,(D j z)^2))^2 ∂μ)=w^2 := by
  let A (j : ι) := (η j)^2*(w^2/N)
  have ha (j) : 0≤A j := mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hN.le)
  have hA : Summable A := hη.mul_right _
  have hSum : (∑' j,A j)=w^2/N := by
    unfold A
    rw [tsum_mul_right,hSquarePartition,one_mul]
  have hMass (j) : (∫ z,(D j z)^2 ∂μ)=A j := by
    unfold A
    have he := hMarg j
    rw [mul_pow] at he
    field_simp [hN.ne']
    linarith only [he]
  have hCore := actual_countable_square_partial_trace μ D A (w^2/N) (div_nonneg (sq_nonneg _) hN.le)
    hI ha hMass hA hSum hPoint
  have hEq : (fun z=>(χ z*Real.sqrt (∑' j,(D j z)^2))^2)=ᵐ[μ]
      fun z=>(Real.sqrt (∑' j,(D j z)^2))^2 := by
    filter_upwards [hSign] with z hz
    rcases hz with h|h
    · rw [mul_pow,h,one_mul]
    · simp [h]
  refine ⟨hCore.1.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,hCore.2]
  field_simp [hN.ne']

#print axioms actual_countable_square_partial_trace
#print axioms actual_countable_partition_marginal
end
end LiebFiniteSpinSewing
