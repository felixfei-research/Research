import TaggedStationaryLimit
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

theorem actual_stationary_compensator_mean (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) (θ T cPlus cMinus t : ℝ) (hA : 0<brownianScale T)
    (hT : 0≤T) (ht : 0≤t) :
    (∫ ω,actualJumpCompensator η θ T cPlus cMinus t ω ∂μ) =
      (t:ℂ)*stationaryMarkedExponent ρ cPlus cMinus θ T := by
  let A := brownianScale T
  let ν := volume.restrict (Icc 0 (T*t))
  let f (s : ℝ) (ω : Ω) := centeredIntensity η θ A cPlus cMinus (s,ω)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hm : Measurable (Function.uncurry f) := centered_intensity_measurable η h0 h1 θ A cPlus cMinus hA
  have hfi : Integrable (Function.uncurry f) (ν.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable (centeredSup θ A cPlus cMinus)
      (Eventually.of_forall (fun x => centered_intensity_bound η h0 h1 θ A cPlus cMinus hA x))
  have hm0 s : (∫ ω,f s ω ∂μ)=0 := by
    have hside d φ : (∫ ω,centeredSide η d φ A (s,ω) ∂μ)=0 := by
      exact stationary_centered_series_mean (oneSidedJumpTerm φ A) (fun n ω => η.value d n (s,ω)) ρ
        h0 h1 (summable_jump_norm φ A hA)
        (fun n => (η.measurable_value d n).comp (measurable_const.prodMk measurable_id))
        (fun n => Eventually.of_forall (fun ω => η.binary_value d n (s,ω))) (fun n => η.mean d n s)
    have hi d φ : Integrable (fun ω => centeredSide η d φ A (s,ω)) μ :=
      Integrable.of_bound (((measurable_centered_side η h0 h1 d φ A hA).comp
        (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (s,ω)))).aestronglyMeasurable)
        (∑' n,‖oneSidedJumpTerm φ A n‖)
        (Eventually.of_forall (fun ω => centered_side_norm η h0 h1 d φ A hA (s,ω)))
    dsimp only [f,centeredIntensity]
    rw [integral_add ((hi true θ).const_mul _) ((hi false (-θ)).const_mul _),
      integral_const_mul,integral_const_mul,hside,hside]
    ring
  have hEq (ω : Ω) : actualJumpCompensator η θ T cPlus cMinus t ω =
      (∫ s,f s ω ∂ν) + (t:ℂ)*stationaryMarkedExponent ρ cPlus cMinus θ T :=
    sub_eq_iff_eq_add.mp (actual_time_compensator_decompose η h0 h1 θ T cPlus cMinus t hA hT ht ω)
  simp_rw [hEq]
  have hI : Integrable (fun ω => ∫ s,f s ω ∂ν) μ := by
    simpa only [Function.uncurry] using hfi.integral_prod_right
  rw [integral_add hI (integrable_const _),←integral_integral_swap hfi]
  simp [hm0]
end TaggedAlphaTwo
