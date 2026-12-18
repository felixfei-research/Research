import WassersteinShearBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

def derivativeSlope (f : ℝ → ℝ) (x k : ℝ) (z : ℝ) :=
  if z=x then k else slope f x z

theorem derivativeSlope_tendsto {f : ℝ → ℝ} {x k : ℝ} (h : HasDerivAt f k x) :
    Tendsto (derivativeSlope f x k) (𝓝 x) (𝓝 k) := by
  have he : 𝓝 x = (𝓝[≠] x) ⊔ (𝓝[{x}] x) := by
    rw [←nhdsWithin_union]
    simp
  rw [he,tendsto_sup]
  constructor
  · refine (hasDerivAt_iff_tendsto_slope.mp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ x := hz
    simp [derivativeSlope,hz']
  · rw [nhdsWithin_singleton, tendsto_pure_left]
    simp [derivativeSlope]
    exact fun _ hs => mem_of_mem_nhds hs

theorem rescaled_path_chain {f a : ℝ → ℝ} {x d v : ℝ} (h : HasDerivAt f d x)
    (ha : Tendsto (fun s => (a s-x)/s^2) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun s => (f (a s)-f x)/s^2) (𝓝[≠] 0) (𝓝 (d*v)) := by
  have hpow : Tendsto (fun s : ℝ => s^2) (𝓝[≠] 0) (𝓝 0) :=
    (by
      have C : ContinuousAt (fun s : ℝ => s^2) 0 := (continuous_id.pow 2).continuousAt
      simpa using C.tendsto.mono_left nhdsWithin_le_nhds)
  have ha' : Tendsto a (𝓝[≠] 0) (𝓝 x) := by
    have H := (ha.mul hpow).const_add x
    rw [mul_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s≠0 := hs
    field_simp
    <;> ring
  have H := ((derivativeSlope_tendsto h).comp ha').mul ha
  refine H.congr' ?_
  apply Eventually.of_forall
  intro s
  by_cases e : a s=x
  · simp [Function.comp_apply,e]
  · simp only [Function.comp_apply,derivativeSlope,if_neg e,slope_def_module,smul_eq_mul]
    field_simp [sub_ne_zero.mpr e]
    <;> ring

def jetPhysX (f g : ℝ→ℝ) (z : ℝ×ℝ) :=
  -(deriv f (gaussianCDF z.2)*g (gaussianCDF z.1))/gaussianPDFReal 0 1 z.1

def jetPhysY (f g : ℝ→ℝ) (z : ℝ×ℝ) :=
  (deriv g (gaussianCDF z.1)*f (gaussianCDF z.2))/gaussianPDFReal 0 1 z.2

theorem physical_perturbation_first_variation (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (z : ℝ×ℝ) :
    Tendsto (fun s => ((physicalPerturbation f g hf.continuous.measurable hg.continuous.measurable s z).1-z.1)/s^2)
      (𝓝[≠] 0) (𝓝 (jetPhysX f g z)) ∧
    Tendsto (fun s => ((physicalPerturbation f g hf.continuous.measurable hg.continuous.measurable s z).2-z.2)/s^2)
      (𝓝[≠] 0) (𝓝 (jetPhysY f g z)) := by
  have h := commutator_second_jet f g hf.continuous.measurable hg.continuous.measurable
    (gaussianCDF z.1) (gaussianCDF z.2) _ _
    ((hf (gaussianCDF z.2)).hasDerivAt) ((hg (gaussianCDF z.1)).hasDerivAt)
  have hx := rescaled_path_chain (gaussInverse_deriv (realCDF_gauss_in01 z.1)) h.1
  have hy := rescaled_path_chain (gaussInverse_deriv (realCDF_gauss_in01 z.2)) h.2
  constructor
  · simpa [physicalPerturbation,gaussianCoordinatePair,unCoordinate,jetPhysX,gaussInverse_left,div_eq_mul_inv,mul_comm] using hx
  · simpa [physicalPerturbation,gaussianCoordinatePair,unCoordinate,jetPhysY,gaussInverse_left,div_eq_mul_inv,mul_comm] using hy

end HermiteGap
