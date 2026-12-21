import SteklovActualRectangleCount
import SteklovActualRectangleGeometry
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
The sharp lower asymptotic is attained by real rectangles of full
length one and half-thickness asymptotic to α/(π n), followed by their
explicit normalization along the actual diameter. The only outside
spectral facts are the individual separated eigenmode records used
in the rectangle-count module and the classical similarity scaling.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace SharpSteklov

def extremalPhysicalRectangleHalfThickness (n : ℕ) : ℝ :=
  stripAlpha/(Real.pi*((n:ℝ)+1))

theorem extremalPhysicalRectangleHalfThickness_pos (n : ℕ) :
    0<extremalPhysicalRectangleHalfThickness n :=
  div_pos stripAlpha_positive (mul_pos Real.pi_pos (by positivity))

def extremalPhysicalNormalizedRectangle (n : ℕ) : DiameterAlignedBody :=
  physicalNormalizedRectangle (1/2) (extremalPhysicalRectangleHalfThickness n)
    (by norm_num) (extremalPhysicalRectangleHalfThickness_pos n)

/-- The classical Euclidean similarity covariance, applied to the
explicit physical rectangle normalization (scale is (1/D)). -/
def ClassicalRectangleNormalizationScaling
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) (σ : ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ a h (ha : 0<a) (hh : 0<h) (j : ℕ),
    normalizedSpectrum (physicalNormalizedRectangle a h ha hh) j=physicalRectangleDiameter a h*σ a h j

theorem actual_extremal_rectangle_eventual_upper_thickness :
    ∀ᶠ n : ℕ in atTop,extremalPhysicalRectangleHalfThickness n<1/2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*stripAlpha/Real.pi)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hB : 2*stripAlpha < (n:ℝ)*Real.pi :=
    ((div_lt_iff₀ Real.pi_pos).mp hN).trans_le (mul_le_mul_of_nonneg_right hNR Real.pi_pos.le)
  unfold extremalPhysicalRectangleHalfThickness
  apply (div_lt_iff₀ (mul_pos Real.pi_pos (by positivity))).2
  nlinarith only [hB,Real.pi_pos]

private theorem rect_inner_root_lt_alpha {s : ℝ} (hs : 0<s) (hs' : s<1) :
    stripRootEven s<stripAlpha := by
  obtain ⟨hR,hReq⟩ := stripRootEven_spec hs
  by_contra h
  have he := evenDisp_strictMonoOn.monotoneOn stripAlpha_positive hR (le_of_not_gt h)
  rw [stripAlpha_solve,hReq] at he
  exact (not_le_of_gt hs') he

private theorem physical_rectangle_unit_long_side_diameter (h : ℝ) :
    (1:ℝ)≤physicalRectangleDiameter (1/2) h := by
  have hQ : 1/2≤Real.sqrt ((1/2:ℝ)^2+h^2) := by
    calc
      (1/2:ℝ) = Real.sqrt ((1/2:ℝ)^2) := by
        rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg h))
  unfold physicalRectangleDiameter
  linarith only [hQ]

theorem actual_rectangles_attain_upper_slope_from_classical_separation
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) (σ : ℝ → ℝ → ℕ → ℝ)
    (hSep : ∀ a h, 0<h → h<a → ClassicalRectangleSeparatedSpectrum a h (σ a h))
    (hScale : ClassicalRectangleNormalizationScaling normalizedSpectrum σ)
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
      (Real.pi/stripAlpha-δ)*(n:ℝ)≤normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n := by
  let c := Real.pi/stripAlpha
  have hc : 0<c := div_pos Real.pi_pos stripAlpha_positive
  let s := max (1/2:ℝ) (1-δ/(2*c))
  have hs : 0<s := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have hs' : s<1 := max_lt (by norm_num) (by have := div_pos hδ (by positivity : 0<2*c); linarith)
  have hSc : c-δ<c*s := by
    have H := mul_le_mul_of_nonneg_left (le_max_right (1/2:ℝ) (1-δ/(2*c))) hc.le
    change c*(1-δ/(2*c))≤c*s at H
    have e : c*(1-δ/(2*c))=c-δ/2 := by field_simp [hc.ne'] <;> ring
    rw [e] at H
    linarith only [H,hδ]
  let r := stripRootEven s/stripAlpha
  have hr : r<1 := (div_lt_iff₀ stripAlpha_positive).2
    (by simpa only [one_mul] using rect_inner_root_lt_alpha hs hs')
  obtain ⟨N,hN⟩ := exists_nat_gt ((r+3)/(1-r))
  filter_upwards [actual_extremal_rectangle_eventual_upper_thickness,eventually_ge_atTop N,
    eventually_ge_atTop (4:ℕ)] with n hnThin hnN hn₄
  let h := extremalPhysicalRectangleHalfThickness n
  let M := n-3
  have hh : 0<h := extremalPhysicalRectangleHalfThickness_pos n
  have hD : h<1/2 := hnThin
  have hnR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hnN
  have hnSub : (M:ℝ)=(n:ℝ)-3 := by
    exact Nat.cast_sub (show 3≤n by omega)
  have hG : r+3<(n:ℝ)*(1-r) :=
    ((div_lt_iff₀ (sub_pos.mpr hr)).mp hN).trans_le
      (mul_le_mul_of_nonneg_right hnR (sub_nonneg.mpr hr.le))
  have hBudget : (2*(1/2)*stripRootEven s)/(Real.pi*h)≤(M:ℝ) := by
    have e : (2*(1/2)*stripRootEven s)/(Real.pi*h)=r*((n:ℝ)+1) := by
      dsimp only [h,extremalPhysicalRectangleHalfThickness,r]
      field_simp [Real.pi_ne_zero,stripAlpha_positive.ne',
        show (n:ℝ)+1≠0 by positivity] <;> ring
    rw [e,hnSub]
    nlinarith only [hG]
  have hLower : s/h≤σ (1/2) h n :=
    actual_four_sided_rectangle_spectral_lower hh hD hs hs'.le
      (hSep (1/2) h hh hD) hBudget (show M+2<n by dsimp only [M]; omega)
  have hScaleN : normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n =
      physicalRectangleDiameter (1/2) h*σ (1/2) h n :=
    hScale (1/2) h (by norm_num) hh n
  have hExp : s/h=c*s*((n:ℝ)+1) := by
    dsimp only [h,extremalPhysicalRectangleHalfThickness,c]
    field_simp [Real.pi_ne_zero,stripAlpha_positive.ne',
      show (n:ℝ)+1≠0 by positivity] <;> ring
  change (c-δ)*(n:ℝ)≤normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n
  calc
    _ ≤ (c*s)*(n:ℝ) := mul_le_mul_of_nonneg_right hSc.le (Nat.cast_nonneg n)
    _ ≤ c*s*((n:ℝ)+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hc.le hs.le)
    _ = s/h := hExp.symm
    _ ≤ physicalRectangleDiameter (1/2) h*(s/h) := by
      conv_lhs => rw [← one_mul (s/h)]
      exact mul_le_mul_of_nonneg_right (physical_rectangle_unit_long_side_diameter h) (div_nonneg hs.le hh.le)
    _ ≤ _ := by
      rw [hScaleN]
      exact mul_le_mul_of_nonneg_left hLower (physicalRectangleDiameter_positive (by norm_num : (0:ℝ)<1/2)).le

#print axioms actual_rectangles_attain_upper_slope_from_classical_separation
end SharpSteklov
