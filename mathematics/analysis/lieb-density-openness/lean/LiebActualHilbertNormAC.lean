import LiebActualHilbertApproximationLocality

/-! The actual Hilbert norm Sobolev chain: first derive strong
continuity for arbitrary L²-converging sequences by the true
subsequence criterion, then realize the AC representative of the norm
of a differentiable Hilbert-valued function using its actual smooth
regularization. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1800000
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

theorem actual_Hilbert_unit_slot_memLp
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (U W : X→H) (hU : AEStronglyMeasurable U μ) (hB : ∀ x,‖U x‖≤1)
    (hW : MemLp W 2 μ) :
    MemLp (fun x=>inner ℝ (U x) (W x)) 2 μ := by
  apply hW.of_le_mul (hU.inner hW.aestronglyMeasurable) (c:=1)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

theorem actual_Hilbert_norm_gradient_strong_without_pointwise
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (U : ℕ→X→H) (u : X→H) (W : ℕ→X→H) (w : X→H)
    (hU : ∀ n,MemLp (U n) 2 μ) (hu : MemLp u 2 μ)
    (hW : ∀ n,MemLp (W n) 2 μ) (hw : MemLp w 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ x,‖W n x-w x‖^2 ∂μ) atTop (𝓝 0))
    (hLoc : ∀ᵐ x ∂μ,u x=0→w x=0) :
    Tendsto (fun n=>∫ x,(inner ℝ (actualHilbertDirection (U n x)) (W n x)-
      inner ℝ (actualHilbertDirection (u x)) (w x))^2 ∂μ) atTop (𝓝 0) := by
  let UL (n : ℕ) := (hU n).toLp (U n)
  let uL := hu.toLp u
  have hUL : Tendsto UL atTop (𝓝 uL) := actual_toLp_strong_from_squared_integral μ U u hU hu hS
  have hWI (n) := (memLp_two_iff_integrable_sq_norm (hW n).aestronglyMeasurable).mp (hW n)
  have hwI := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hDiff (n) := (memLp_two_iff_integrable_sq_norm ((hW n).sub hw).aestronglyMeasurable).mp ((hW n).sub hw)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp (hUL.comp hns)).exists_seq_tendsto_ae
  have hAe' : ∀ᵐ x ∂μ,Tendsto (fun n=>U (ns (ms n)) x) atTop (𝓝 (u x)) := by
    have hAll : ∀ᵐ x ∂μ,∀ n,UL n x=U n x := ae_all_iff.mpr fun n=>(hU n).coeFn_toLp
    filter_upwards [hAe,hAll,hu.coeFn_toLp] with x hx hAll' hu'
    have hu'' : uL x=u x := hu'
    change Tendsto (fun n=>UL (ns (ms n)) x) atTop (𝓝 (uL x)) at hx
    simpa only [hAll',hu''] using hx
  refine ⟨ms,?_⟩
  exact actual_norm_gradient_L2_continuity μ (fun n=>U (ns (ms n))) u (fun n=>W (ns (ms n))) w
    (fun n=>(hU (ns (ms n))).aestronglyMeasurable) hu.aestronglyMeasurable
    (fun n=>(hW (ns (ms n))).aestronglyMeasurable) hw.aestronglyMeasurable
    (fun n=>hWI (ns (ms n))) hwI (fun n=>hDiff (ns (ms n))) ((hSd.comp hns).comp hms.tendsto_atTop) hAe' hLoc

theorem actual_regularized_Hilbert_norm_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℝ→H) (hD : ∀ t,HasDerivAt U (W t) t)
    (ε t : ℝ) (hε : 0<ε) :
    HasDerivAt (fun s=>actualRegularizedHilbertNorm ε (U s))
      (inner ℝ (actualRegularizedHilbertDirection ε (U t)) (W t)) t := by
  have h := (actual_regularized_Hilbert_norm_derivative ε hε U
    (ContinuousLinearMap.smulRight 1 (W t)) t (hD t).hasFDerivAt).hasDerivAt
  simpa only [ContinuousLinearMap.comp_apply,innerSL_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,one_smul] using h

theorem actual_differentiable_Hilbert_norm_AC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℝ→H) (hD : ∀ t,HasDerivAt U (W t) t)
    (hU : MemLp U 2) (hW : MemLp W 2) :
    HasACIntervalRepresentation (fun t=>‖U t‖)
      (fun t=>inner ℝ (actualHilbertDirection (U t)) (W t)) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n) : 0<ε n := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n : ℕ) (t : ℝ) := actualRegularizedHilbertNorm (ε n) (U t)
  let DA (n : ℕ) (t : ℝ) := inner ℝ (actualRegularizedHilbertDirection (ε n) (U t)) (W t)
  let a (t : ℝ) := ‖U t‖
  let da (t : ℝ) := inner ℝ (actualHilbertDirection (U t)) (W t)
  have hA (n) : MemLp (A n) 2 := by
    have hQ : AEStronglyMeasurable (fun t=>‖U t‖^2+(ε n)^2) volume :=
      (hU.aestronglyMeasurable.norm.pow 2).add aestronglyMeasurable_const
    have hM : AEStronglyMeasurable (A n) volume :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hQ).sub aestronglyMeasurable_const
    apply hU.of_le_mul hM (c:=1)
    filter_upwards [] with t
    have h := actual_Hilbert_norm_regularized_value (ε n) (hε n).le (U t)
    change ‖actualRegularizedHilbertNorm (ε n) (U t)‖≤1*‖U t‖
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1,one_mul] using h.2.1
  have hDA (n) : MemLp (DA n) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ W
      (actual_regularized_Hilbert_direction_measurable volume U hU.aestronglyMeasurable (ε n))
      (fun t=>actual_regularized_Hilbert_direction_bound (ε n) (hε n) (U t)) hW
  have hda : MemLp da 2 :=
    actual_Hilbert_unit_slot_memLp volume _ W
      (actual_Hilbert_direction_measurable volume U hU.aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (U t)) hW
  have ha : MemLp a 2 := hU.norm
  have hV := actual_Hilbert_regularized_value_L2 volume U hU.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU) ε hε hεL
  have hG := actual_Hilbert_regularized_gradient_L2 volume U W hU.aestronglyMeasurable hW.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW) ε hε hεL
  obtain ⟨B,hBA,hBC,_,hRep,_⟩ := actual_AC_representative_from_strong_approximants A DA a da hA ha hDA hda
    (fun n=>actual_classical_derivative_interval_representation (A n) (DA n) (hDA n)
      (fun t=>actual_regularized_Hilbert_norm_hasDerivAt U W hD (ε n) t (hε n))) hV hG
  have hUC : Continuous U := continuous_iff_continuousAt.mpr fun t=>(hD t).continuousAt
  have hEq : B=a := MeasureTheory.Measure.eq_of_ae_eq hBA hBC hUC.norm
  rwa [hEq] at hRep

theorem actual_Hilbert_norm_Sobolev_representative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    (U W : ℕ→ℝ→H) (u w : ℝ→H)
    (hU : ∀ n,MemLp (U n) 2) (hu : MemLp u 2)
    (hW : ∀ n,MemLp (W n) 2) (hw : MemLp w 2)
    (hD : ∀ n t,HasDerivAt (U n) (W n t) t)
    (hS : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0)) :
    let da (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
    ∃ a : ℝ→ℝ, a=ᵐ[volume] (fun t=>‖u t‖) ∧ Continuous a ∧ MemLp a 2 ∧ MemLp da 2 ∧
      HasACIntervalRepresentation a da ∧
      (∫ t,(da t)^2)≤∫ t,‖w t‖^2 := by
  dsimp only
  let A (n : ℕ) (t : ℝ) := ‖U n t‖
  let DA (n : ℕ) (t : ℝ) := inner ℝ (actualHilbertDirection (U n t)) (W n t)
  let a0 (t : ℝ) := ‖u t‖
  let da (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
  have hDA (n) : MemLp (DA n) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ (W n)
      (actual_Hilbert_direction_measurable volume (U n) (hU n).aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (U n t)) (hW n)
  have hda : MemLp da 2 :=
    actual_Hilbert_unit_slot_memLp volume _ w (actual_Hilbert_direction_measurable volume u hu.aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (u t)) hw
  have hLoc := actual_Hilbert_Sobolev_approximation_locality U W u w hU hu hW hw hD hS hSd
  have hF := actual_Hilbert_norm_value_strong volume U u (fun n=>(hU n).aestronglyMeasurable) hu.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hU n).sub hu).aestronglyMeasurable).mp ((hU n).sub hu)) hS
  have hG := actual_Hilbert_norm_gradient_strong_without_pointwise volume U u W w hU hu hW hw hS hSd hLoc
  obtain ⟨a,hEq,hC,ham,haRep,_⟩ := actual_AC_representative_from_strong_approximants A DA a0 da
    (fun n=>(hU n).norm) hu.norm hDA hda
    (fun n=>actual_differentiable_Hilbert_norm_AC (U n) (W n) (hD n) (hU n) (hW n)) hF hG
  refine ⟨a,hEq,hC,ham,hda,haRep,?_⟩
  have hdI := (memLp_two_iff_integrable_sq hda.aestronglyMeasurable).mp hda
  have hwI := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  apply integral_mono hdI hwI
  intro t
  have h := (abs_real_inner_le_norm (actualHilbertDirection (u t)) (w t)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (actual_Hilbert_direction_bound (u t)))
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

#print axioms actual_Hilbert_unit_slot_memLp
#print axioms actual_Hilbert_norm_gradient_strong_without_pointwise
#print axioms actual_regularized_Hilbert_norm_hasDerivAt
#print axioms actual_differentiable_Hilbert_norm_AC
#print axioms actual_Hilbert_norm_Sobolev_representative
end
end LiebFiniteSpinSewing
