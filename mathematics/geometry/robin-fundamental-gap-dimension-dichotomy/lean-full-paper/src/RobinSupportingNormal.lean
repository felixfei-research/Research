import RobinPhysicalGaussGreen
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem radial_gauge_subadd (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (x y : Point dim) :
    radialGauge K c (x+y)≤radialGauge K c x+radialGauge K c y := by
  unfold radialGauge SharpSteklov.steklovGauge
  exact gauge_add_le (SharpSteklov.steklov_centered_convex K.convex.closure c)
    (absorbent_nhds_zero (SharpSteklov.steklov_centered_nhds (by rwa [K.interiorClosure]))) x y

theorem gauge_derivative_supports (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {x : Point dim} (hx : DifferentiableAt ℝ (radialGauge K c) x) (y : Point dim) :
    fderiv ℝ (radialGauge K c) x y≤radialGauge K c y := by
  let F := fun t : ℝ=>radialGauge K c (x+t•y)
  have hd : HasDerivAt F (fderiv ℝ (radialGauge K c) x y) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
    have H0 : HasFDerivAt (radialGauge K c) (fderiv ℝ (radialGauge K c) x) (x+(0:ℝ)•y) := by simpa using hx.hasFDerivAt
    have H := H0.comp_hasDerivAt (0:ℝ) h
    simpa [F] using H
  have H := hd.tendsto_slope_zero_right
  apply le_of_tendsto H
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ), ε∈Ioi 0)] with t ht
  have hb := radial_gauge_subadd K hc x (t•y)
  rw [radial_gauge_smul K c ht.le] at hb
  change t⁻¹ • (F (0+t)-F 0) ≤ _
  simp only [F,zero_add,zero_smul,add_zero,smul_eq_mul]
  calc
    _ ≤ t⁻¹*(t*radialGauge K c y) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

theorem gauge_normal_supports_boundary (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (θ : Sphere dim) (hθ : DifferentiableAt ℝ (radialGauge K c) θ.val)
    {y : Point dim} (hy : y∈closure K.carrier) :
    fderiv ℝ (radialGauge K c) θ.val (y-radialBoundary K c θ)≤0 := by
  have hG : radialGauge K c (y-c)≤1 := by
    have hClosed : IsClosed {x : Point dim | radialGauge K c (x-c)≤1} :=
      isClosed_le ((radial_gauge_continuous K hc).comp (continuous_id.sub continuous_const)) continuous_const
    apply closure_minimal _ hClosed hy
    intro z hz
    exact ((centered_gauge_interior K hc z).2 hz).le
  have h1 : fderiv ℝ (radialGauge K c) θ.val (radialRadius K c θ•θ.val)=1 := by
    rw [map_smul,gauge_euler K c θ.val hθ,smul_eq_mul,radialRadius,
      inv_mul_cancel₀ (radial_gauge_pos K hc (sphere_nonzero θ)).ne']
  rw [show y-radialBoundary K c θ=(y-c)-radialRadius K c θ•θ.val by unfold radialBoundary;abel,
    map_sub,h1]
  exact sub_nonpos.mpr ((gauge_derivative_supports K hc hθ (y-c)).trans hG)

#print axioms gauge_derivative_supports
#print axioms gauge_normal_supports_boundary
end RobinFull
