import RobinRadialPointTrace
import RobinRadialSurfaceFinite
import SteklovDilationGapIntegrated

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Pointwise Topology Interval
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000

theorem radial_ray_ofReal_integral (k : ℕ) {R : ℝ} (hR : 0≤R)
    (f : ℝ→ℝ) (hf : Continuous f) (hn : ∀ r∈Icc (0:ℝ) R,0≤f r) :
    ENNReal.ofReal (∫ r in (0:ℝ)..R,r^k*f r) =
      ∫⁻ r in Ioo (0:ℝ) R,ENNReal.ofReal (r^k)*ENNReal.ofReal (f r) := by
  rw [SharpSteklov.steklov_interval_lintegral_nonneg hR (fun r : ℝ => r^k*f r) ((continuous_id.pow _).mul hf)
    (fun r hr => mul_nonneg (pow_nonneg hr.1 _) (hn r hr))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  exact ENNReal.ofReal_mul (pow_nonneg hr.1.le _)

theorem radial_trace_lintegral_bound (K : CenteredRegion dim) {u : Point dim→ℝ} (hu : ContDiff ℝ 1 u)
    {m M C δ : ℝ} (hm : 0<m)
    (hR : ∀ θ : Sphere dim,m≤radialRadius K.region K.center θ ∧ radialRadius K.region K.center θ≤M)
    (hC : 0≤C) (hW : ∀ θ : Sphere dim, radialSurfaceWeight K.region K.center θ≤C)
    (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ENNReal.ofReal (δ*m*(m/2)^(dim-1))*(∫⁻ x, ENNReal.ofReal ((u x)^2) ∂surfaceMeasure K) ≤
      ENNReal.ofReal (2*C)*(∫⁻ x in K.region.carrier, ENNReal.ofReal ((u x)^2)) +
      ENNReal.ofReal (δ^2*M^2*C)*smoothEnergy K.region u := by
  let D := K.region
  let c := K.center
  let A (θ : Sphere dim) := ∫⁻ r in Ioo (0:ℝ) (radialRadius D c θ),
    ENNReal.ofReal (r^(dim-1))*ENNReal.ofReal ((u (c+r•θ.val))^2)
  let B (θ : Sphere dim) := ∫⁻ r in Ioo (0:ℝ) (radialRadius D c θ),
    ENNReal.ofReal (r^(dim-1))*ENNReal.ofReal (gradientSq u (c+r•θ.val))
  let S (θ : Sphere dim) := ENNReal.ofReal (radialSurfaceWeight D c θ)*ENNReal.ofReal ((u (radialBoundary D c θ))^2)
  have hS : Measurable S := (ENNReal.measurable_ofReal.comp (radial_surface_weight_measurable D K.inside)).mul
    (ENNReal.measurable_ofReal.comp ((hu.continuous.comp (radial_boundary_continuous D K.inside)).pow 2).measurable)
  have hA : Measurable A := by
    let F : Sphere dim × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2^(dim-1))*ENNReal.ofReal ((u (c+p.2•p.1.val))^2)
    have hF : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp ((hu.continuous.pow 2).measurable.comp (by fun_prop)))
    have hM : MeasurableSet {p : Sphere dim × ℝ | 0<p.2 ∧ p.2<radialRadius D c p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((radial_radius_continuous D K.inside).measurable.comp measurable_fst))
    have H := (hF.indicator hM).lintegral_prod_right' (ν:=volume)
    convert H using 1
    funext θ
    unfold A
    rw [←lintegral_indicator measurableSet_Ioo]
    rfl
  have hB : Measurable B := by
    let F : Sphere dim × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2^(dim-1))*ENNReal.ofReal (gradientSq u (c+p.2•p.1.val))
    have hF : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp ((gradient_sq_continuous hu).measurable.comp (by fun_prop)))
    have hM : MeasurableSet {p : Sphere dim × ℝ | 0<p.2 ∧ p.2<radialRadius D c p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((radial_radius_continuous D K.inside).measurable.comp measurable_fst))
    have H := (hF.indicator hM).lintegral_prod_right' (ν:=volume)
    convert H using 1
    funext θ
    unfold B
    rw [←lintegral_indicator measurableSet_Ioo]
    rfl
  have hcoef : 0≤δ*m*(m/2)^(dim-1) := by positivity
  have hPT (θ : Sphere dim) :
      ENNReal.ofReal (δ*m*(m/2)^(dim-1))*S θ ≤
      ENNReal.ofReal (2*C)*A θ + ENNReal.ofReal (δ^2*M^2*C)*B θ := by
    have H := ENNReal.ofReal_le_ofReal (radial_smooth_endpoint D K.inside hu hm hR hδ hδ2 θ)
    have hRf : 0≤radialRadius D c θ := (radial_radius_pos D K.inside θ).le
    have huC : Continuous (fun r : ℝ=>u (c+r•θ.val)) := hu.continuous.comp (by fun_prop)
    have hgC : Continuous (fun r : ℝ=>gradientSq u (c+r•θ.val)) := (gradient_sq_continuous hu).comp (by fun_prop)
    have hA0 : 0≤∫ r in (0:ℝ)..radialRadius D c θ,r^(dim-1)*(u (c+r•θ.val))^2 := by
      apply intervalIntegral.integral_nonneg hRf
      intro r hr
      exact mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)
    have hB0 : 0≤∫ r in (0:ℝ)..radialRadius D c θ,r^(dim-1)*gradientSq u (c+r•θ.val) := by
      apply intervalIntegral.integral_nonneg hRf
      intro r hr
      exact mul_nonneg (pow_nonneg hr.1 _) (gradient_sq_nonneg _ _)
    rw [ENNReal.ofReal_mul hcoef,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul (by positivity : 0≤δ^2*M^2),
      radial_ray_ofReal_integral (dim-1) hRf _ (huC.pow 2) (fun _ _=>sq_nonneg _),
      radial_ray_ofReal_integral (dim-1) hRf _ hgC (fun _ _=>gradient_sq_nonneg _ _)] at H
    change _ ≤ ENNReal.ofReal 2*A θ+ENNReal.ofReal (δ^2*M^2)*B θ at H
    calc
      _ ≤ ENNReal.ofReal C*(ENNReal.ofReal (δ*m*(m/2)^(dim-1))*ENNReal.ofReal ((u (radialBoundary D c θ))^2)) := by
        dsimp [S]
        rw [show ENNReal.ofReal (δ*m*(m/2)^(dim-1))*(ENNReal.ofReal (radialSurfaceWeight D c θ)*ENNReal.ofReal ((u (radialBoundary D c θ))^2)) =
          ENNReal.ofReal (radialSurfaceWeight D c θ)*(ENNReal.ofReal (δ*m*(m/2)^(dim-1))*ENNReal.ofReal ((u (radialBoundary D c θ))^2)) by ac_rfl]
        gcongr
        exact hW θ
      _ ≤ ENNReal.ofReal C*(ENNReal.ofReal 2*A θ+ENNReal.ofReal (δ^2*M^2)*B θ) := mul_le_mul_left' H _
      _ = _ := by rw [mul_add,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hC]; congr 2 <;> ring
  have H := lintegral_mono hPT (μ:=sphereMeasure dim)
  rw [lintegral_const_mul _ hS,lintegral_add_left (hA.const_mul _),
    lintegral_const_mul _ hA,lintegral_const_mul _ hB] at H
  change ENNReal.ofReal (δ*m*(m/2)^(dim-1))*(∫⁻ θ,S θ ∂sphereMeasure dim) ≤ _ at H
  have hSi := radial_surface_integral D K.inside (fun x => ENNReal.ofReal ((u x)^2)) (ENNReal.measurable_ofReal.comp (hu.continuous.pow 2).measurable)
  change (∫⁻ x, ENNReal.ofReal ((u x)^2) ∂surfaceMeasure K) = ∫⁻ θ,S θ ∂sphereMeasure dim at hSi
  rw [←hSi] at H
  have hAi := polar_region_iterated D K.inside (fun x=>ENNReal.ofReal ((u x)^2))
    (ENNReal.measurable_ofReal.comp (hu.continuous.pow 2).measurable)
  have hBi := polar_region_iterated D K.inside (fun x=>ENNReal.ofReal (gradientSq u x))
    (ENNReal.measurable_ofReal.comp (gradient_sq_continuous hu).measurable)
  change (∫⁻ x in D.carrier, ENNReal.ofReal ((u x)^2)) = ∫⁻ θ,A θ ∂sphereMeasure dim at hAi
  change smoothEnergy D u = ∫⁻ θ,B θ ∂sphereMeasure dim at hBi
  rwa [←hAi,←hBi] at H

#print axioms radial_trace_lintegral_bound
end RobinFull
