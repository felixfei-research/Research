import SteklovRadialSliceMeasurable

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovMassDensity (u : Plane→ℝ) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((u z)^2)
def steklovEnergyDensity (u : Plane→ℝ) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (steklovSmoothGradientSq u z)

theorem steklov_massDensity_measurable {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    Measurable (steklovMassDensity u) := ENNReal.measurable_ofReal.comp (hu.continuous.pow 2).measurable
theorem steklov_energyDensity_measurable {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    Measurable (steklovEnergyDensity u) :=
  ENNReal.measurable_ofReal.comp (steklov_smooth_gradient_continuous hu).measurable

theorem steklov_radial_energy_lintegral_bound (K : DiameterAlignedBody) (c : Plane)
    (i : Fin 4) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) :
    (∫⁻ r in Ioo (0:ℝ) (steklovRadialRadius K c i t),
      ENNReal.ofReal r*ENNReal.ofReal ((steklovRadialDeriv u c i t r)^2)) ≤
      ENNReal.ofReal 2*steklovRadialIntegral K c i (steklovEnergyDensity u) t := by
  unfold steklovRadialIntegral
  have hM : Measurable (fun r : ℝ=>ENNReal.ofReal r*
      steklovEnergyDensity u (c+r • steklovSquareDir i t)) :=
    ENNReal.measurable_ofReal.mul ((steklov_energyDensity_measurable hu).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable)
  rw [←lintegral_const_mul _ hM]
  apply lintegral_mono
  intro r
  have H:=ENNReal.ofReal_le_ofReal (steklov_radial_deriv_bound u c i ht r)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at H
  change _ ≤ ENNReal.ofReal 2*(ENNReal.ofReal r*ENNReal.ofReal (steklovSmoothGradientSq u (c+r • steklovSquareDir i t)))
  rw [mul_left_comm]
  exact mul_le_mul_left' H _


theorem steklov_radial_point_trace (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {m M δ t : ℝ} (hm : 0<m) (hmR : m≤steklovRadialRadius K c i t)
    (hRM : steklovRadialRadius K c i t≤M) (hδ : 0<δ) (hδ2 : δ≤1/2) (ht : t∈Icc (-1:ℝ) 1) :
    ENNReal.ofReal (δ*m^2)*steklovMassDensity u (steklovRadialChart K c i t) ≤
      ENNReal.ofReal 4*steklovRadialIntegral K c i (steklovMassDensity u) t+
      ENNReal.ofReal (4*δ^2*M^2)*steklovRadialIntegral K c i (steklovEnergyDensity u) t := by
  have H := steklov_weighted_trace_lintegral hm hmR hRM hδ hδ2
    (steklovRadialFun u c i t) (steklovRadialDeriv u c i t)
    (steklov_radial_fun_cont hu c i t) (steklov_radial_deriv_cont hu c i t)
    (steklov_radial_fun_hasDeriv hu c i t)
  change ENNReal.ofReal (δ*m^2)*steklovMassDensity u (steklovRadialChart K c i t)≤
    ENNReal.ofReal 4*steklovRadialIntegral K c i (steklovMassDensity u) t+
      ENNReal.ofReal (2*δ^2*M^2)*(∫⁻ r in Ioo (0:ℝ) (steklovRadialRadius K c i t),
        ENNReal.ofReal r*ENNReal.ofReal ((steklovRadialDeriv u c i t r)^2)) at H
  apply H.trans
  calc
    _ ≤ ENNReal.ofReal 4*steklovRadialIntegral K c i (steklovMassDensity u) t+
      ENNReal.ofReal (2*δ^2*M^2)*(ENNReal.ofReal 2*steklovRadialIntegral K c i (steklovEnergyDensity u) t) := by
        gcongr
        exact steklov_radial_energy_lintegral_bound K c i hu ht
    _ = _ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2*δ^2*M^2)]
      congr 3
      ring

theorem steklov_radial_point_coercive (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {M t : ℝ} (hRM : steklovRadialRadius K c i t≤M) (ht : t∈Icc (-1:ℝ) 1) :
    steklovRadialIntegral K c i (steklovMassDensity u) t≤
      ENNReal.ofReal (M^2)*steklovMassDensity u (steklovRadialChart K c i t)+
      ENNReal.ofReal (2*M^2)*steklovRadialIntegral K c i (steklovEnergyDensity u) t := by
  have hp:=steklov_radial_radius_pos K hc i t
  have H := steklov_weighted_coercive_lintegral hp
    (steklovRadialFun u c i t) (steklovRadialDeriv u c i t)
    (steklov_radial_fun_cont hu c i t) (steklov_radial_deriv_cont hu c i t)
    (steklov_radial_fun_hasDeriv hu c i t)
  let R:=steklovRadialRadius K c i t
  change steklovRadialIntegral K c i (steklovMassDensity u) t≤
    ENNReal.ofReal (R^2)*steklovMassDensity u (steklovRadialChart K c i t)+
      ENNReal.ofReal (R^2)*(∫⁻ r in Ioo (0:ℝ) R,
        ENNReal.ofReal r*ENNReal.ofReal ((steklovRadialDeriv u c i t r)^2)) at H
  have hR2 : R^2≤M^2:=pow_le_pow_left₀ hp.le hRM 2
  apply H.trans
  calc
    _ ≤ ENNReal.ofReal (M^2)*steklovMassDensity u (steklovRadialChart K c i t)+
      ENNReal.ofReal (M^2)*(ENNReal.ofReal 2*steklovRadialIntegral K c i (steklovEnergyDensity u) t) := by
        gcongr
        · exact steklov_radial_energy_lintegral_bound K c i hu ht
    _ = _ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg M)]
      congr 3
      ring

#print axioms steklov_radial_energy_lintegral_bound
#print axioms steklov_radial_point_trace
#print axioms steklov_radial_point_coercive
end SharpSteklov
