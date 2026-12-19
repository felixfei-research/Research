import HardyHigherAdapter
open Set MeasureTheory Metric
namespace HardyShortTime

noncomputable def fkHigher (M Q : ℝ) := M-1-Q
noncomputable def fkDiff (a r Q : ℝ) := Q-a^2/r^2

/-- The same FK exponential and integrated-potential expectations as in the
ordered isometry, with exact zero-lag term (1) removed. -/
theorem fk_kernel_local_point {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA0 : ∀ ω, 0 ≤ A ω) (hA : Integrable A μ)
    (hE : Integrable (fun ω => Real.exp (A ω)) μ)
    {a r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hwhole : (∫ ω,Real.exp (A ω) ∂μ) ≤ D*(1+(r^a)⁻¹)) :
    (0 ≤ fkHigher (∫ ω, Real.exp (A ω) ∂μ) (∫ ω,A ω ∂μ) ∧
    fkHigher (∫ ω, Real.exp (A ω) ∂μ) (∫ ω,A ω ∂μ) ≤ D*(1+(r^a)⁻¹)) ∧
    |fkDiff a r (∫ ω,A ω ∂μ)| ≤ D*(1+(r^a)⁻¹) + a^2/r^2 := by
  have hQ : 0 ≤ ∫ ω,A ω ∂μ := integral_nonneg hA0
  have hExp : (∫ ω,1 + A ω ∂μ) ≤ ∫ ω, Real.exp (A ω) ∂μ :=
    integral_mono ((integrable_const (1:ℝ)).add hA) hE (fun ω => Real.add_one_le_exp (A ω) |>.trans_eq' (add_comm _ _))
  rw [integral_add (integrable_const (1:ℝ)) hA] at hExp
  simp at hExp
  unfold fkHigher fkDiff
  refine ⟨⟨by linarith, by linarith⟩,?_⟩
  calc
    _ ≤ |∫ ω,A ω ∂μ|+|a^2/r^2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hQ,abs_of_nonneg (by positivity : 0 ≤ a^2/r^2)]
      linarith

/-- Unit-ball integrability bounds from only the ordinary polar power
integrals, with the singular origin discarded by its actual null mass. -/
theorem unit_ball_fk_local {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) {a D : ℝ} (hD : 0 ≤ D)
    (hzero : μ ({0} : Set E) = 0) (M Q : E → ℝ)
    (hPoint : ∀ z ≠ 0, (0 ≤ fkHigher (M z) (Q z) ∧ fkHigher (M z) (Q z) ≤
          D*(1+(‖z‖^a)⁻¹)) ∧ |fkDiff a ‖z‖ (Q z)| ≤ D*(1+(‖z‖^a)⁻¹)+a^2/‖z‖^2)
    (hHigher : IntegrableOn (fun z => fkHigher (M z) (Q z)) (ball 0 1) μ)
    (hDiff : IntegrableOn (fun z => |fkDiff a ‖z‖ (Q z)|) (ball 0 1) μ)
    (hOne : IntegrableOn (fun _ : E => (1:ℝ)) (ball 0 1) μ)
    (hPower : IntegrableOn (fun z : E => (‖z‖^a)⁻¹) (ball 0 1) μ)
    (hInv : IntegrableOn (fun z : E => 1/‖z‖^2) (ball 0 1) μ) :
    (∫ z in ball 0 1, fkHigher (M z) (Q z) ∂μ) ≤
      D*((∫ _z in ball 0 1,(1:ℝ) ∂μ) + (∫ z in ball 0 1,(‖z‖^a)⁻¹ ∂μ)) ∧
    (∫ z in ball 0 1, |fkDiff a ‖z‖ (Q z)| ∂μ) ≤
      D*((∫ _z in ball 0 1,(1:ℝ) ∂μ) + (∫ z in ball 0 1,(‖z‖^a)⁻¹ ∂μ)) +
      a^2*(∫ z in ball 0 1,1/‖z‖^2 ∂μ) := by
  let S := ball (0:E) 1
  have hAE : ∀ᵐ z ∂μ.restrict S, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using (le_antisymm (by
      have h := Measure.restrict_le_self (s := S) (μ := μ) ({0} : Set E)
      rwa [hzero] at h) bot_le : μ.restrict S ({0} : Set E) = 0)
  have hP : IntegrableOn (fun z : E => D*(1+(‖z‖^a)⁻¹)) S μ := (hOne.add hPower).const_mul _
  have hI : IntegrableOn (fun z : E => a^2 / ‖z‖^2) S μ := by
    simpa only [div_eq_mul_inv,one_mul] using hInv.const_mul (a^2)
  have hPI : IntegrableOn (fun z : E => D*(1+(‖z‖^a)⁻¹)+a^2/‖z‖^2) S μ := hP.add hI
  have hAEd : ∀ᵐ z ∂μ.restrict S, |fkDiff a ‖z‖ (Q z)| ≤ D*(1+(‖z‖^a)⁻¹)+a^2/‖z‖^2 :=
    hAE.mono (fun z hz => (hPoint z hz).2)
  constructor
  · calc
      _ ≤ ∫ z in S,D*(1+(‖z‖^a)⁻¹) ∂μ :=
        integral_mono_ae hHigher hP (hAE.mono (fun z hz => (hPoint z hz).1.2))
      _ = _ := by rw [integral_const_mul,integral_add hOne hPower]
  · calc
      _ ≤ ∫ z in S,D*(1+(‖z‖^a)⁻¹)+a^2/‖z‖^2 ∂μ :=
        integral_mono_ae hDiff hPI hAEd
      _ = _ := by
        have hs1 : (∫ z in S,D*(1+(‖z‖^a)⁻¹) ∂μ) =
            D*((∫ _z in S,(1:ℝ) ∂μ)+(∫ z in S,(‖z‖^a)⁻¹ ∂μ)) := by
          rw [integral_const_mul,integral_add hOne hPower]
        have hs2 : (∫ z in S,a^2/‖z‖^2 ∂μ) = a^2*(∫ z in S,1/‖z‖^2 ∂μ) := by
          simpa only [div_eq_mul_inv,one_mul] using
            (integral_const_mul (μ := μ.restrict S) (a^2) (fun z : E => (‖z‖^2)⁻¹))
        exact (integral_add hP hI).trans (congrArg₂ (· + ·) hs1 hs2)
end HardyShortTime
