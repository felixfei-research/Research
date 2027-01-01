import RobinShellFluxPolar
import RobinShellLimit
import RobinRadialSurfaceDensity
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology Interval
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2500000

def shellSample (K : Region dim) (c : Point dim) (v : Point dim) (φ : Point dim→ℝ)
    (ε : ℝ) (θ : Sphere dim) (t : ℝ) : ℝ :=
  radialRadius K c θ *
    ((radialRadius K c θ*(1-ε+ε*t))^(dim-1)*
       (fderiv ℝ (radialGauge K c) θ.val v *
       φ (c+(radialRadius K c θ*(1-ε+ε*t))•θ.val)))

theorem shell_sample_measurable (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) (ε : ℝ) :
    Measurable (fun p : Sphere dim × ℝ=>shellSample K c v φ ε p.1 p.2) := by
  unfold shellSample
  have hR := (radial_radius_continuous K hc).comp (continuous_fst : Continuous (Prod.fst : Sphere dim × ℝ→Sphere dim))
  have hD : Measurable (fun p : Sphere dim × ℝ=>fderiv ℝ (radialGauge K c) p.1.val v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
      ((measurable_fderiv ℝ (radialGauge K c)).comp (measurable_subtype_coe.comp measurable_fst))
  exact hR.measurable.mul ((show Continuous (fun p : Sphere dim × ℝ=>radialRadius K c p.1*(1-ε+ε*p.2)) by fun_prop).measurable.pow_const _
    |>.mul (hD.mul (hφ.comp (by fun_prop)).measurable))

theorem shell_sample_point_limit (K : Region dim) (c v : Point dim) {φ : Point dim→ℝ}
    (hφ : Continuous φ) (θ : Sphere dim) (t : ℝ) :
    Tendsto (fun ε=>shellSample K c v φ ε θ t) (𝓝 0)
      (𝓝 (shellSample K c v φ 0 θ t)) := by
  apply Continuous.continuousAt
  unfold shellSample
  fun_prop

theorem shell_sample_bound (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ θ : Sphere dim, ∀ t ∈ Ioo (0:ℝ) 1,
      ‖shellSample K c v φ ε θ t‖≤C := by
  obtain ⟨m,M,hm,hR⟩:=radial_radius_bounds K hc
  obtain ⟨L,hL,hDG⟩:=radial_gauge_deriv_uniform K hc
  obtain ⟨A,hA⟩:=(K.compactClosure.image hφ).isBounded.exists_norm_le
  have hA0 : 0≤A := (norm_nonneg _).trans (hA _ (mem_image_of_mem φ (subset_closure hc)))
  have hM0 : 0≤M := by
    obtain ⟨θ⟩:=show Nonempty (Sphere dim) from ⟨Classical.choice ((NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ)≤1) : (sphere (0:Point dim) 1).Nonempty).coe_sort)⟩
    exact hm.le.trans ((hR θ).1.trans (hR θ).2)
  refine ⟨M*(M^(dim-1)*(L*‖v‖*A)),by positivity,?_⟩
  intro ε hε θ t ht
  let r := radialRadius K c θ*(1-ε+ε*t)
  have hR0 := (radial_radius_pos K hc θ).le
  have h1 : 0≤1-ε+ε*t := by linarith [hε.2,mul_nonneg hε.1 ht.1.le]
  have h2 : 1-ε+ε*t≤1 := by nlinarith [hε.2,mul_nonneg hε.1 (sub_nonneg.mpr ht.2.le)]
  have hr0 : 0≤r:=mul_nonneg hR0 h1
  have hrR : r≤radialRadius K c θ:=by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_left h2 hR0]
  have hrM := hrR.trans (hR θ).2
  have hpoint : c+r•θ.val∈closure K.carrier := by
    by_cases H : r<radialRadius K c θ
    · exact subset_closure ((radial_mem_iff K hc θ hr0).2 H)
    · have h := le_antisymm hrR (le_of_not_gt H)
      rw [show c+r•θ.val=radialBoundary K c θ by rw [h];rfl]
      exact frontier_subset_closure (radial_boundary_mem K hc θ)
  have hφA := hA _ (mem_image_of_mem φ hpoint)
  unfold shellSample
  change ‖radialRadius K c θ*(r^(dim-1)*(fderiv ℝ (radialGauge K c) θ.val v*φ (c+r•θ.val)))‖≤_
  simp only [norm_mul,norm_pow,Real.norm_eq_abs]
  rw [abs_of_nonneg hR0,abs_of_nonneg hr0]
  apply mul_le_mul (hR θ).2
  · apply mul_le_mul (pow_le_pow_left₀ hr0 hrM _)
    · have H := (fderiv ℝ (radialGauge K c) θ.val).le_opNorm v
      rw [Real.norm_eq_abs] at H
      exact mul_le_mul (H.trans (mul_le_mul_of_nonneg_right (hDG _) (norm_nonneg _)))
        (by simpa [Real.norm_eq_abs] using hφA) (abs_nonneg _) (by positivity)
    · positivity
    · positivity
  · positivity
  · exact hM0

#print axioms shell_sample_measurable
#print axioms shell_sample_point_limit
#print axioms shell_sample_bound
end RobinFull
