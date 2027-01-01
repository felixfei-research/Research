import RobinRadialFTC
import RobinRadialSurfaceDensity
import RobinGradientEnergy
import RobinPolarIterated

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology Interval
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem radial_smooth_endpoint (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {u : Point dim→ℝ} (hu : ContDiff ℝ 1 u)
    {m M δ : ℝ} (hm : 0<m) (hR : ∀ θ : Sphere dim, m≤radialRadius K c θ ∧ radialRadius K c θ≤M)
    (hδ : 0<δ) (hδ2 : δ≤1/2) (θ : Sphere dim) :
    (δ*m*(m/2)^(dim-1))*(u (radialBoundary K c θ))^2 ≤
      2*(∫ r in (0:ℝ)..radialRadius K c θ,
        r^(dim-1)*(u (c+r•θ.val))^2)+
      δ^2*M^2*(∫ r in (0:ℝ)..radialRadius K c θ,
        r^(dim-1)*gradientSq u (c+r•θ.val)) := by
  let f (r : ℝ) := u (c+r•θ.val)
  let df (r : ℝ) := fderiv ℝ u (c+r•θ.val) θ.val
  have hf : Continuous f := hu.continuous.comp (by fun_prop)
  have hd : Continuous df := ((hu.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
  have hderiv (r : ℝ) : HasDerivAt f (df r) r := by
    have hg : HasDerivAt (fun r : ℝ=>c+r•θ.val) θ.val r := by
      simpa using ((hasDerivAt_id r).smul_const θ.val).const_add c
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt r hg
  have HH := weighted_radial_trace (dim-1) hm (hR θ).1 (hR θ).2 hδ hδ2 f df hf hd hderiv
  have hI : (∫ r in (0:ℝ)..radialRadius K c θ,r^(dim-1)*(df r)^2) ≤
      ∫ r in (0:ℝ)..radialRadius K c θ,r^(dim-1)*gradientSq u (c+r•θ.val) := by
    apply intervalIntegral.integral_mono_on (radial_radius_pos K hc θ).le
    · exact (continuous_id.pow _ |>.mul (hd.pow 2)).intervalIntegrable _ _
    · exact ((continuous_id.pow _).mul ((gradient_sq_continuous hu).comp (by fun_prop))).intervalIntegrable _ _
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1 _)
    have H := derivative_bound θ.val (fderiv ℝ u (c+r•θ.val))
    rw [sphere_norm θ,one_pow,one_mul] at H
    exact H
  apply HH.trans
  gcongr

#print axioms radial_smooth_endpoint
end RobinFull
