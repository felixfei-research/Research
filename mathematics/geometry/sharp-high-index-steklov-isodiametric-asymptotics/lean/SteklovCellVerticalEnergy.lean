import SteklovCellChainRule

/-!
Actual vertical slice of the convex-cell energy inequality.  Only
integrability of the literal gradients is required for the Fubini step;
the integrands and the Jacobian factor are calculated from the chart.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

def probeEnergyDensity (u : PlanarTest) (x y : ℝ) : ℝ :=
  (deriv (fun z : ℝ => u z y) x)^2 + (deriv (u x) y)^2

theorem steklov_cell_energy_density_compare {a c : ℝ → ℝ} {u : PlanarTest}
    {x y a' c' η : ℝ}
    (ha : HasDerivAt a a' x) (hc : HasDerivAt c c' x)
    (hu : DifferentiableAt ℝ (fun v : ℝ × ℝ => u v.1 v.2) (x,y))
    (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ha₁ : 1-η ≤ a x) (ha₂ : a x ≤ 1+η)
    (hb : |c'+a'*y| ≤ η) :
    a x * probeEnergyDensity (affineVerticalTest a c u) x (a x*y+c x) ≤
      (1+4*η) * probeEnergyDensity u x y := by
  have hap : 0 < a x := by linarith
  have hy : (a x*y+c x-c x)/a x = y := by field_simp [hap.ne'] <;> ring
  have huX : DifferentiableAt ℝ (fun v : ℝ × ℝ => u v.1 v.2)
      (x,(a x*y+c x-c x)/a x) := by rwa [hy]
  have hDx := deriv_affineVerticalTest_x (z := a x*y+c x) ha hc hap.ne' huX.hasFDerivAt
  let y₀ := (a x*y+c x-c x)/a x
  have dCurve : HasDerivAt (fun v : ℝ => (x,v)) (0,1) y₀ :=
    (hasDerivAt_const y₀ x).prodMk (hasDerivAt_id y₀)
  have hSlice : DifferentiableAt ℝ (u x) y₀ := by
    simpa only [Function.comp_apply] using
      (HasFDerivAt.comp_hasDerivAt y₀ huX.hasFDerivAt dCurve).differentiableAt
  have hDy := deriv_affineVerticalTest_y (a := a) (c := c) (x := x) (z := a x*y+c x) hSlice
  rw [hy] at hDx hDy
  unfold probeEnergyDensity
  rw [hDx,hDy]
  exact triangular_cell_energy_near_identity hη hsmall ha₁ ha₂ hb

/-- Integrates the physical energy in the true vertical cell at each
admissible x.  The assumptions are integrability of named gradients,
rather than a supplied energy comparison or a Dirichlet-form model. -/
theorem steklov_cell_vertical_energy_le {a c : ℝ → ℝ} {u : PlanarTest}
    {x h a' c' η : ℝ} (hh : 0 < h)
    (ha : HasDerivAt a a' x) (hc : HasDerivAt c c' x)
    (hu : ∀ y ∈ Icc (-h) h, DifferentiableAt ℝ (fun v : ℝ × ℝ => u v.1 v.2) (x,y))
    (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ha₁ : 1-η ≤ a x) (ha₂ : a x ≤ 1+η)
    (hb : ∀ y ∈ Icc (-h) h, |c'+a'*y| ≤ η)
    (hPush : IntervalIntegrable
      (fun y : ℝ => a x*probeEnergyDensity (affineVerticalTest a c u) x (a x*y+c x)) volume (-h) h)
    (hFlat : IntervalIntegrable (fun y => (1+4*η)*probeEnergyDensity u x y) volume (-h) h) :
    (∫ z in a x*(-h)+c x..a x*h+c x, probeEnergyDensity (affineVerticalTest a c u) x z) ≤
      (1+4*η)*(∫ y in -h..h, probeEnergyDensity u x y) := by
  have hap : 0 < a x := by linarith
  let φ (z : ℝ) := probeEnergyDensity (affineVerticalTest a c u) x z
  have hChange :
      (∫ z in a x*(-h)+c x..a x*h+c x, φ z) = a x*(∫ y in -h..h, φ (a x*y+c x)) := by
    calc
      _ = ∫ z in a x*(-h)+c x..a x*h+c x, φ (a x*((z-c x)/a x)+c x) := by
        apply intervalIntegral.integral_congr
        intro z _
        have h : a x*((z-c x)/a x)+c x = z := by field_simp [hap.ne'] <;> ring
        simp only [h]
      _ = _ := affine_vertical_interval_integral (a x) (c x) h hap.ne' (fun y => φ (a x*y+c x))
  have hi := intervalIntegral.integral_mono_on (neg_le_self hh.le) hPush hFlat
    (fun y hy => steklov_cell_energy_density_compare ha hc (hu y hy) hη hsmall ha₁ ha₂ (hb y hy))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  exact hChange.trans_le hi

#print axioms steklov_cell_energy_density_compare
#print axioms steklov_cell_vertical_energy_le

end SharpSteklov
