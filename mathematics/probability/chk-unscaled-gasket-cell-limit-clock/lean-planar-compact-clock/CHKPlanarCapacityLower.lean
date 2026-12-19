import CHKPlanarGradient
open Set MeasureTheory intervalIntegral
open scoped ENNReal
namespace CHKClock

noncomputable def rayGradientEnergy (u : ConeNode 2→ℝ) (φ r : ℝ) :=
  r*‖wedgeGradient u (rayS r φ) (rayT r φ)‖^2

noncomputable def angularAnnulus (u : ConeNode 2→ℝ) (A B : ℝ) :=
  ∫ φ in 0..wedgeAngle, ∫ r in A..B, rayGradientEnergy u φ r

noncomputable def triangleSum (u : ConeNode 2→ℝ) : ℝ≥0∞ :=
  ∑' x,∑' y,(wedgeTriangleEnergy u x y false+wedgeTriangleEnergy u x y true)

/-- One-dimensional absolutely continuous restrictions of actual continuous
P1 interpolation on the wedge, and the polar integral over an annulus. -/
structure PolarRayRules (u : ConeNode 2→ℝ) (A B : ℝ) : Prop where
  angularIntegrable : IntervalIntegrable (fun φ => ∫ r in A..B, rayGradientEnergy u φ r)
    volume 0 wedgeAngle
  annulusLeFull : ENNReal.ofReal (angularAnnulus u A B) ≤ triangleSum u
  ray_facts : ∀ φ∈Icc 0 wedgeAngle,
    let D : ℝ→ℝ := deriv (rayInterp u φ)
    IntervalIntegrable D volume A B ∧ IntervalIntegrable (fun r => r*D r^2) volume A B ∧
      IntervalIntegrable (rayGradientEnergy u φ) volume A B ∧
      (∫ r in A..B,D r)=rayInterp u φ B-rayInterp u φ A ∧
      (∀ᵐ r ∂volume.restrict (Ioc A B), |D r| ≤ ‖wedgeGradient u (rayS r φ) (rayT r φ)‖)

theorem lower_nonnegative_trace_energy {u : ConeNode 2→ℝ} {R : ℝ}
    (hR : 1<R) (hu : grounded R u) (hf : coneEnergy u≠⊤)
    (hsmall : 0≤1-6*Real.sqrt (coneEnergy u).toReal)
    (hP : PolarRayRules u 2 (R+1)) :
    Real.sqrt 3*wedgeAngle*(1-6*Real.sqrt (coneEnergy u).toReal)^2 /
        Real.log ((R+1)/2) ≤ (coneEnergy u).toReal := by
  let K := (1-6*Real.sqrt (coneEnergy u).toReal)^2 / Real.log ((R+1)/2)
  have hlog : 0<Real.log ((R+1)/2) :=
    Real.log_pos ((one_lt_div (by norm_num)).2 (by linarith))
  have hθ : 0≤wedgeAngle := by unfold wedgeAngle; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hR0 : 0≤R := by linarith
  have hKφ (φ : ℝ) (hφ : φ∈Icc 0 wedgeAngle) :
      K≤∫ r in 2..R+1,rayGradientEnergy u φ r := by
    obtain ⟨hD,hED,hG,hFTC,hBound⟩ := hP.ray_facts φ hφ
    let D := deriv (rayInterp u φ)
    change (∫ r in 2..R+1,D r) = _ at hFTC
    have hL := planar_radial_lower (a := 2) (b := R+1) (by norm_num) (by linarith) D hD hED
    obtain ⟨hinner,houter⟩ := ray_inner_outer hu hf hR0 hφ
    rw [hFTC,houter,zero_sub,neg_sq] at hL
    have hS := sq_le_sq' (show -(rayInterp u φ 2)≤1-6*Real.sqrt (coneEnergy u).toReal by linarith)
      hinner
    have hKDL : K ≤ _ := div_le_div_of_nonneg_right hS hlog.le
    apply hKDL.trans (hL.trans ?_)
    rw [integral_of_le (by linarith : (2:ℝ)≤R+1),integral_of_le (by linarith : (2:ℝ)≤R+1)]
    refine integral_mono_ae hED.1 hG.1 ?_
    filter_upwards [hBound,ae_restrict_mem measurableSet_Ioc] with r h hr
    have hr0 : 0≤r := by linarith [hr.1]
    have hs := sq_le_sq' ((abs_le.1 h).1) ((abs_le.1 h).2)
    exact mul_le_mul_of_nonneg_left hs hr0
  have hA : wedgeAngle*K ≤ angularAnnulus u 2 (R+1) := by
    have hmono := intervalIntegral.integral_mono_on hθ intervalIntegral.intervalIntegrable_const hP.angularIntegrable hKφ
    simpa [angularAnnulus] using hmono
  have hEENN : ENNReal.ofReal (Real.sqrt 3) * triangleSum u ≤ coneEnergy u := by
    rw [full_planar_energy_identity]
    exact le_self_add
  have hm : ENNReal.ofReal (Real.sqrt 3*(wedgeAngle*K)) ≤ coneEnergy u := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact (mul_le_mul_left' ((ENNReal.ofReal_le_ofReal hA).trans hP.annulusLeFull) _).trans hEENN
  have hm' := ENNReal.toReal_mono hf hm
  rw [ENNReal.toReal_ofReal (by positivity)] at hm'
  convert hm' using 1
  dsimp [K]
  ring
end CHKClock
