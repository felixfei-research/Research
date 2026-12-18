import TaggedStationaryActual
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

theorem actual_time_compensator_decompose (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) (θ T cPlus cMinus t : ℝ) (hA : 0<brownianScale T)
    (hT : 0≤T) (ht : 0≤t) (ω : Ω) :
    actualJumpCompensator η θ T cPlus cMinus t ω - (t:ℂ)*stationaryMarkedExponent ρ cPlus cMinus θ T =
      ∫ s in Icc 0 (T*t),centeredIntensity η θ (brownianScale T) cPlus cMinus (s,ω) := by
  let A := brownianScale T
  let ν := volume.restrict (Icc 0 (T*t))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hs : Measurable (fun s => centeredIntensity η θ A cPlus cMinus (s,ω)) :=
    (centered_intensity_measurable η h0 h1 θ A cPlus cMinus hA).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun s => centeredIntensity η θ A cPlus cMinus (s,ω)) ν :=
    Integrable.of_bound hs.aestronglyMeasurable (centeredSup θ A cPlus cMinus)
      (Eventually.of_forall (fun s => centered_intensity_bound η h0 h1 θ A cPlus cMinus hA (s,ω)))
  unfold actualJumpCompensator
  rw [show (fun s => jumpIntensity η θ (brownianScale T) cPlus cMinus (s,ω)) = (fun s =>
      centeredIntensity η θ A cPlus cMinus (s,ω) + ((1-ρ : ℝ):ℂ)*
        ((cPlus:ℂ)*oneSidedExponent θ A+(cMinus:ℂ)*oneSidedExponent (-θ) A)) from
      funext (fun s => actual_decompose η h0 h1 θ A cPlus cMinus hA (s,ω))]
  rw [integral_add hi (integrable_const _),integral_const,measureReal_restrict_apply_univ,
    Real.volume_real_Icc,sub_zero,max_eq_left (mul_nonneg hT ht)]
  unfold stationaryMarkedExponent
  simp only [Complex.real_smul]
  push_cast
  dsimp only [A]
  ring

theorem actual_stationary_compensator_square_rate (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) (θ T cPlus cMinus H : ℝ) (hA : 0<brownianScale T)
    (hT : 0≤T) (hH : 0≤H) :
    ∃ Y : Ω→ℝ, Measurable Y ∧ Integrable Y μ ∧ (∀ ω,0≤Y ω) ∧
      (∫ ω,Y ω ∂μ) ≤ H^2*fixedVariance ρ θ cPlus cMinus * (T/(brownianScale T)^2)^2 ∧
      ∀ ω t, 0≤t → t≤H →
        ‖actualJumpCompensator η θ T cPlus cMinus t ω - (t:ℂ)*stationaryMarkedExponent ρ cPlus cMinus θ T‖^2 ≤ Y ω := by
  let A := brownianScale T
  obtain ⟨Y,hm,hYi,hY0,hYmean,hY⟩ :=
      stationary_time_uniform_square (μ:=μ) (centered_intensity_measurable η h0 h1 θ A cPlus cMinus hA)
        (centered_intensity_bound η h0 h1 θ A cPlus cMinus hA) (centeredSup_nonneg θ A cPlus cMinus)
        (mul_nonneg hT hH) (centered_intensity_variance η h0 h1 θ A cPlus cMinus · hA)
  refine ⟨Y,hm,hYi,hY0,hYmean.trans_eq ?_,?_⟩
  · dsimp only [A]
    ring
  · intro ω t ht htH
    rw [actual_time_compensator_decompose η h0 h1 θ T cPlus cMinus t hA hT ht]
    exact hY ω (T*t) (mul_nonneg hT ht) (mul_le_mul_of_nonneg_left htH hT)

end TaggedAlphaTwo
