import WassersteinHermiteCutoffDraft
import WassersteinHermiteGaussianDraft
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem gaussian_moment_mul_of_norm_rpow (c : ℝ≥0) (p a : ℝ) (hp : 2≤p) (ha : 0≤a)
    (W : E → E) (hW : AEStronglyMeasurable W ((volume : Measure E).withDensity fun x=>gaussianShape c x))
    (hInt : Integrable (fun x=>‖W x‖^p) ((volume : Measure E).withDensity fun x=>gaussianShape c x)) :
    Integrable (fun x=>(1+‖x‖)^a*‖W x‖) ((volume : Measure E).withDensity fun x=>gaussianShape c x) := by
  have hμ := gaussianShape_moment (E:=E) c (2*a) (by linarith)
  have h01 := gaussianShape_moment (E:=E) c 0 (by norm_num)
  simp only [Real.rpow_zero] at h01
  refine ((hμ.add (h01.add hInt))).mono' ?_ ?_
  · have hC : Continuous (fun x : E=>(1+‖x‖)^a) :=
      (continuous_const.add continuous_norm).rpow_const (fun x=>.inl (by positivity))
    exact hC.aestronglyMeasurable.mul hW.norm
  filter_upwards [] with x
  change ‖(1+‖x‖)^a*‖W x‖‖ ≤ (1+‖x‖)^(2*a)+(1+‖W x‖^p)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [show 2*a=a*(2:ℕ) by norm_num; ring, Real.rpow_mul (by positivity),Real.rpow_natCast]
  have hw : ‖W x‖^2≤1+‖W x‖^p := by
    by_cases h : ‖W x‖≤1
    · have hb := Real.rpow_le_one (norm_nonneg _) h (show 0≤(2:ℝ) by norm_num)
      rw [Real.rpow_two] at hb
      linarith [Real.rpow_nonneg (norm_nonneg (W x)) p]
    · have hb := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hp
      rw [Real.rpow_two] at hb
      linarith
  nlinarith [sq_nonneg ((1+‖x‖)^a-‖W x‖)]

theorem norm_power_tangent (p : ℝ) (hp : 2≤p) (a b : E) :
    ‖a‖^p + p * inner ℝ (dualField p (fun _ : E=>a) a) b ≤ ‖a+b‖^p := by
  have hm : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ => ‖a+t • b‖) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ k l hk hl hkl
    have he : a+(k • x+l • y) • b=k • (a+x • b)+l • (a+y • b) := by
      have hA : k • a+l • a=a := by rw [←add_smul,hkl,one_smul]
      conv_lhs => rw [← hA]
      simp only [smul_eq_mul]
      module
    change ‖a+(k • x+l • y) • b‖ ≤ k*‖a+x • b‖+l*‖a+y • b‖
    rw [he]
    exact (norm_add_le _ _).trans_eq (by simp only [norm_smul,Real.norm_of_nonneg hk,Real.norm_of_nonneg hl])
  have hconv : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ=>‖a+t • b‖^p) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy k l hk hl hkl
    have hh := hm.2 hx hy hk hl hkl
    refine (Real.rpow_le_rpow (norm_nonneg _) hh (by linarith : 0≤p)).trans ?_
    exact (convexOn_rpow (by linarith : 1 ≤ p)).2
      (show ‖a+x • b‖∈Ici 0 from norm_nonneg _) (show ‖a+y • b‖∈Ici 0 from norm_nonneg _) hk hl hkl
  have hD := firstVariation_normPower p (by linarith) a b 0
  have h := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hD
  simp [slope,dualField,real_inner_smul_left] at h ⊢
  linarith

theorem action_minimal_of_dual_annihilation (p : ℝ) (hp : 2≤p)
    (μ : Measure E) (V W : E → E)
    (hV : Integrable (fun x=>‖V x‖^p) μ) (hU : Integrable (fun x=>‖V x+W x‖^p) μ)
    (hPair : Integrable (fun x=>inner ℝ (dualField p V x) (W x)) μ)
    (hZero : (∫ x, inner ℝ (dualField p V x) (W x) ∂μ)=0) :
    momentAction p μ V≤momentAction p μ (V+W) := by
  have h := integral_mono (hV.add (hPair.const_mul p)) hU
    (fun x=>norm_power_tangent p hp (V x) (W x))
  simpa [momentAction,Pi.add_apply,integral_add hV (hPair.const_mul p),integral_const_mul,hZero] using h

#print axioms action_minimal_of_dual_annihilation
end WassersteinHermite
