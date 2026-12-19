import CHKPlanarCapacityUpper
open Set MeasureTheory intervalIntegral
open scoped ENNReal
namespace CHKClock

noncomputable def logTrialGradientNorm (R φ r : ℝ) :=
  ‖wedgeGradient (wedgeNodalSample R) (rayS r φ) (rayT r φ)‖

/-- The local equilateral P1 interpolation estimates, taken before radial
integration. The middle estimate is the usual Hessian remainder, and the
two end estimates come from the oscillation along unit edges of the
clipped profile. The constants here are not capacity constants. -/
structure P1TrialGeometricBounds (R K : ℝ) : Prop where
  angularIntegrable : IntervalIntegrable
    (fun φ => ∫ r in 0..R+1, rayGradientEnergy (wedgeNodalSample R) φ r) volume 0 wedgeAngle
  assembly : triangleSum (wedgeNodalSample R) =
    ENNReal.ofReal (angularAnnulus (wedgeNodalSample R) 0 (R+1))
  radialIntegrable : ∀ φ∈Icc 0 wedgeAngle,
    IntervalIntegrable (rayGradientEnergy (wedgeNodalSample R) φ) volume 0 (R+1)
  faceEstimates : ∀ φ∈Icc 0 wedgeAngle, ∀ᵐ r ∂volume.restrict (Ioc 0 (R+1)),
    (r<2 → logTrialGradientNorm R φ r ≤ K/Real.log R) ∧
    (2≤r → r≤R-1 → logTrialGradientNorm R φ r ≤
      1/(r*Real.log R)+K/(r^2*Real.log R)) ∧
    (R-1<r → logTrialGradientNorm R φ r ≤ K/(R*Real.log R))

noncomputable def trialEnvelope (K : ℝ) := 24*K^2+8*K

theorem trial_rules_from_geometry {R K : ℝ} (hR : 3≤R) (hK : 0≤K)
    (hP : P1TrialGeometricBounds R K) : PolarTrialRules R (trialEnvelope K) := by
  let C := trialEnvelope K
  have hC : 0≤C := by dsimp [C,trialEnvelope]; positivity
  have hL : 0<Real.log R := Real.log_pos (by linarith)
  have hR0 : 0<R := by linarith
  refine ⟨hP.angularIntegrable,hP.assembly,fun φ hφ => ⟨hP.radialIntegrable φ hφ,?_⟩⟩
  filter_upwards [hP.faceEstimates φ hφ,ae_restrict_mem measurableSet_Ioc] with r h hr
  have hr0 : 0<r := hr.1
  have hbase : 0≤planarBaseline R r := by
    unfold planarBaseline
    rw [indicator_apply]
    split_ifs <;> positivity
  change r*(logTrialGradientNorm R φ r)^2 ≤ _
  have hn : 0≤logTrialGradientNorm R φ r := norm_nonneg _
  have hsquare {t : ℝ} (h : logTrialGradientNorm R φ r≤t) :
      r*(logTrialGradientNorm R φ r)^2 ≤ r*t^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h _) hr0.le
  by_cases h1 : r<2
  · refine (hsquare (h.1 h1)).trans ?_
    have hA : r*K^2≤2*K^2 := by nlinarith only [h1,sq_nonneg K,
      mul_le_mul_of_nonneg_right h1.le (sq_nonneg K)]
    have hB : (r+1)^2≤9 := by
      have hh := sq_le_sq' (show -(3:ℝ)≤r+1 by linarith) (show r+1≤3 by linarith)
      norm_num at hh; exact hh
    have hh : r*K^2 ≤ C*((r+1)^2)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      have he := mul_le_mul_of_nonneg_right hA (sq_nonneg (r+1))
      have hf := mul_le_mul_of_nonneg_left hB (show 0≤2*K^2 by positivity)
      dsimp [C,trialEnvelope]
      nlinarith only [he,hf,hK,sq_nonneg K]
    calc
      _ = (r*K^2)/(Real.log R)^2 := by ring
      _ ≤ (C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2 :=
        div_le_div_of_nonneg_right (hh.trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left hbase
  · by_cases h2 : r≤R-1
    · have h12 := le_of_not_gt h1
      have hsum := hsquare (h.2.1 h12 h2)
      refine hsum.trans ?_
      have hbase' : planarBaseline R r = r⁻¹/(Real.log R)^2 := by
        unfold planarBaseline
        exact indicator_of_mem (show r∈Ioc 1 R from ⟨by linarith,by linarith⟩) _
      rw [hbase']
      have he : r*(1/(r*Real.log R)+K/(r^2*Real.log R))^2 =
          (r⁻¹+(2*K/r^2+K^2/r^3))/(Real.log R)^2 := by field_simp; ring
      rw [he,add_div]
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hB : (r+1)^2≤4*r^2 :=
        by have hh := sq_le_sq' (show -(2*r)≤r+1 by linarith) (show r+1≤2*r by linarith); nlinarith only [hh]
      have ht : 2*K/r^2+K^2/r^3 ≤ (2*K+K^2)/r^2 := by
        rw [add_div]
        apply add_le_add_left
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤r-1 by linarith)])
      have hA : (2*K+K^2)/r^2 ≤ C*((r+1)^2)⁻¹ := by
        rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
        have hM := mul_le_mul_of_nonneg_left hB (show 0≤2*K+K^2 by positivity)
        have hN : 4*(2*K+K^2)≤C := by dsimp [C,trialEnvelope]; nlinarith
        linarith only [hM,mul_le_mul_of_nonneg_right hN (sq_nonneg r)]
      exact (ht.trans hA).trans (le_add_of_nonneg_right (by positivity))
    · refine (hsquare (h.2.2 (lt_of_not_ge h2))).trans ?_
      have hO : r≤2*R := by linarith [hr.2]
      have he : r*(K/(R*Real.log R))^2=(r*K^2/R^2)/(Real.log R)^2 := by ring
      rw [he]
      have hbound : r*K^2/R^2 ≤ C/R := by
        have h1 := mul_le_mul_of_nonneg_right hO (sq_nonneg K)
        have h2 : 2*K^2≤C := by dsimp [C,trialEnvelope]; nlinarith
        rw [div_le_div_iff₀ (by positivity) hR0]
        have h3 := mul_le_mul_of_nonneg_right h1 hR0.le
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R)
        nlinarith only [h3,h4]
      calc
        _ ≤ (C*((r+1)^2)⁻¹+C/R)/(Real.log R)^2 :=
          div_le_div_of_nonneg_right (hbound.trans (le_add_of_nonneg_left (by positivity))) (sq_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left hbase
end CHKClock
