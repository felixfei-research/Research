import CHKPlanarCapacityLower
import CHKPlanarBoundaryTrial
open Set MeasureTheory intervalIntegral
open scoped ENNReal
namespace CHKClock

noncomputable def planarBaseline (R : ℝ) : ℝ→ℝ :=
  (Ioc 1 R).indicator fun r => r⁻¹/(Real.log R)^2

theorem planarBaseline_integral {R : ℝ} (hR : 1<R) :
    ∫ r in 0..R+1,planarBaseline R r = (Real.log R)⁻¹ := by
  have hR0 : 0<R := by linarith
  have hL : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ)≤R+1),planarBaseline,
    MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (show Ioc 1 R ⊆ Ioc 0 (R+1) by rintro t ⟨h1,h2⟩; exact ⟨by linarith,by linarith⟩),
    ← intervalIntegral.integral_of_le hR.le]
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,integral_inv_of_pos zero_lt_one hR0,div_one]
  field_simp

theorem planarBaseline_integrable {R : ℝ} (hR : 1<R) :
    IntervalIntegrable (planarBaseline R) volume 0 (R+1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0:ℝ)≤R+1),planarBaseline]
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioc]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (show Ioc 1 R ⊆ Ioc 0 (R+1) by rintro t ⟨h1,h2⟩; exact ⟨by linarith,by linarith⟩)]
  have H : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 1 R :=
    (continuousOn_id.inv₀ (by intro x hx; rw [uIcc_of_le hR.le] at hx; change x≠0; linarith [hx.1])).intervalIntegrable
  exact H.1.div_const _

theorem reciprocal_bump_integral {B : ℝ} (hB : 0≤B) :
    (∫ r in 0..B, ((r+1)^2)⁻¹) ≤ 1 := by
  have hD : ∀ r∈Icc (0:ℝ) B, HasDerivAt (fun x : ℝ => -(x+1)⁻¹) (((r+1)^2)⁻¹) r := by
    intro r hr
    have hn : 0<r+1 := by linarith [hr.1]
    convert (((hasDerivAt_id r).add_const (1:ℝ)).inv hn.ne').neg using 1
    simp [div_eq_mul_inv]
  have hCont : ContinuousOn (fun x : ℝ => ((x+1)^2)⁻¹) (uIcc 0 B) := by
    refine ((continuousOn_id.add continuousOn_const).pow _).inv₀ ?_
    intro x hx
    rw [uIcc_of_le hB] at hx
    exact pow_ne_zero _ (show x+1≠0 by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (fun r hr => hD r (by rwa [uIcc_of_le hB] at hr)) hCont.intervalIntegrable]
  simp
  positivity

/-- The classical local P1 Taylor estimates, expressed pointwise for the exact
interpolant of the clipped log profile, not an assumed capacity estimate.
On the regular region the error is quadratic in the reciprocal radius;
the last term bounds the outer kink collar. -/
structure PolarTrialRules (R C : ℝ) : Prop where
  angularIntegrable : IntervalIntegrable
    (fun φ => ∫ r in 0..R+1, rayGradientEnergy (wedgeNodalSample R) φ r) volume 0 wedgeAngle
  triangleAssembly : triangleSum (wedgeNodalSample R) =
    ENNReal.ofReal (angularAnnulus (wedgeNodalSample R) 0 (R+1))
  localTaylor : ∀ φ∈Icc 0 wedgeAngle,
    IntervalIntegrable (rayGradientEnergy (wedgeNodalSample R) φ) volume 0 (R+1) ∧
    ∀ᵐ r ∂volume.restrict (Ioc 0 (R+1)),
      rayGradientEnergy (wedgeNodalSample R) φ r ≤ planarBaseline R r +
        (C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2

theorem trial_annulus_energy_upper {R C : ℝ} (hR : 1<R) (hC : 0≤C)
    (hP : PolarTrialRules R C) :
    angularAnnulus (wedgeNodalSample R) 0 (R+1) ≤
      wedgeAngle*((Real.log R)⁻¹+3*C/(Real.log R)^2) := by
  have hR0 : 0<R := by linarith
  have hB : 0≤R+1 := by linarith
  have hL : 0<Real.log R := Real.log_pos hR
  have hθ : 0≤wedgeAngle := by unfold wedgeAngle; positivity
  have hCont : ContinuousOn (fun x : ℝ => ((x+1)^2)⁻¹) (uIcc 0 (R+1)) := by
    refine ((continuousOn_id.add continuousOn_const).pow _).inv₀ ?_
    intro x hx
    rw [uIcc_of_le hB] at hx
    exact pow_ne_zero _ (show x+1≠0 by linarith [hx.1])
  have hBump := hCont.intervalIntegrable (μ := volume)
  have hφ (φ : ℝ) (hp : φ∈Icc 0 wedgeAngle) :
      (∫ r in 0..R+1, rayGradientEnergy (wedgeNodalSample R) φ r) ≤
          (Real.log R)⁻¹+3*C/(Real.log R)^2 := by
    obtain ⟨hI,hA⟩ := hP.localTaylor φ hp
    have hF := (planarBaseline_integrable hR).add (((hBump.const_mul C).add
       (show IntervalIntegrable (fun _ : ℝ => C/R) volume 0 (R+1) from
       intervalIntegral.intervalIntegrable_const)).div_const ((Real.log R)^2))
    have hM : (∫ r in 0..R+1, rayGradientEnergy (wedgeNodalSample R) φ r) ≤
        ∫ r in 0..R+1, planarBaseline R r+(C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2 := by
      rw [intervalIntegral.integral_of_le hB,intervalIntegral.integral_of_le hB]
      exact integral_mono_ae hI.1 hF.1 hA
    refine hM.trans ?_
    rw [intervalIntegral.integral_add (planarBaseline_integrable hR)
      (((hBump.const_mul C).add intervalIntegral.intervalIntegrable_const).div_const _),
      show (∫ r in 0..R+1,(C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2) =
        (∫ r in 0..R+1,C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2 by
          simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const],
      intervalIntegral.integral_add (hBump.const_mul C) intervalIntegral.intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,planarBaseline_integral hR]
    simp only [sub_zero,smul_eq_mul]
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hb := mul_le_mul_of_nonneg_left (reciprocal_bump_integral hB) hC
    have ho : (R+1)*(C/R)≤2*C := by
      rw [← mul_div_assoc, div_le_iff₀ hR0]
      nlinarith only [hC,hR,mul_nonneg hC (show 0≤R-1 by linarith)]
    linarith
  have H := intervalIntegral.integral_mono_on hθ hP.angularIntegrable
    intervalIntegral.intervalIntegrable_const hφ
  convert H using 1
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
end CHKClock
