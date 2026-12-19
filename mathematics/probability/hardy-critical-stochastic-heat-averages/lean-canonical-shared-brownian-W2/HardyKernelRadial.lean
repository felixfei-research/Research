import HardyWasserstein
open Set MeasureTheory Metric
namespace HardyShortTime

noncomputable def radialRate (d : ℕ) (R : ℝ) : ℝ :=
  if d=3 then 1 else if d=4 then 2*Real.log R else (2*R)^((d:ℝ)-4)

theorem radialRate_nonneg (d : ℕ) {R : ℝ} (hR : 2 ≤ R) : 0 ≤ radialRate d R := by
  unfold radialRate
  split_ifs
  · norm_num
  · have hr : 1 ≤ R := by linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hr)
  · have hr : 0 ≤ 2*R := by linarith
    positivity

theorem radial_tail_integral_bound (d : ℕ) {R : ℝ} (hd : 3 ≤ d) (hR : 2 ≤ R) :
    (∫ r : ℝ in (1:ℝ)..(2*R), r^((d:ℝ)-5)) ≤ radialRate d R := by
  by_cases h3 : d=3
  · subst d
    simpa [radialRate, show (3:ℝ)-5 = -2 by norm_num] using radial_tail_integral_three hR
  by_cases h4 : d=4
  · subst d
    simpa [radialRate, show (4:ℝ)-5 = -1 by norm_num] using radial_tail_integral_four hR
  simpa [radialRate,h3,h4] using radial_tail_integral_higher hR (d:=d) (by omega)

theorem halo_covariance_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (F : E → ℝ)
    {d : ℕ} (hd : 3 ≤ d) {R A K V : ℝ} (hR : 2 ≤ R)
    (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hF : IntegrableOn F (ball 0 (2*R)) μ)
    (hlocal : (∫ z in ball 0 1, F z ∂μ) ≤ A)
    (hpoint : ∀ z ∈ ball 0 (2*R) \ ball 0 1, F z ≤ K/‖z‖^4)
    (hPolarInt : IntegrableOn (fun z : E => K/‖z‖^4) (ball 0 (2*R) \ ball 0 1) μ)
    (hpolar : (∫ z in ball 0 (2*R) \ ball 0 1, (K/‖z‖^4) ∂μ) =
      K*V*(∫ r : ℝ in (1:ℝ)..(2*R),r^((d:ℝ)-5))) :
    (∫ z in ball 0 (2*R), F z ∂μ) ≤ A + K*V*radialRate d R := by
  let B : Set E := ball 0 1
  let H : Set E := ball 0 (2*R) \ B
  have hBD : B ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
  have hmeas : MeasurableSet B := isOpen_ball.measurableSet
  have hmeasH : MeasurableSet H := isOpen_ball.measurableSet.diff hmeas
  have hDH : B ∪ H = ball 0 (2*R) := by
    ext z
    constructor
    · rintro (ha|hb)
      · exact hBD ha
      · exact hb.1
    · intro h
      by_cases ht : z ∈ B
      · exact Or.inl ht
      · exact Or.inr ⟨h,ht⟩
  have hdis : Disjoint B H := Set.disjoint_left.2 (fun _ h h' => h'.2 h)
  rw [← hDH, setIntegral_union hdis hmeasH (hF.mono_set hBD)
    (hF.mono_set (show H ⊆ ball 0 (2*R) from diff_subset))]
  refine add_le_add hlocal ?_
  refine (setIntegral_mono_on (hF.mono_set diff_subset) hPolarInt hmeasH hpoint).trans ?_
  rw [hpolar]
  exact mul_le_mul_of_nonneg_left (radial_tail_integral_bound d hd hR) (mul_nonneg hK hV)
end HardyShortTime
