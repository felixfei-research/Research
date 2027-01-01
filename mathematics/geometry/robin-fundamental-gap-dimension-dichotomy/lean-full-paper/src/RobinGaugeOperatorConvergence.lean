import RobinGaugeDirectionalConvergence
import RobinGradientEnergy
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem euclidean_dual_norm_upper (A : Point dim→L[ℝ]ℝ) :
    ‖A‖≤Real.sqrt (∑ i : Fin dim,(A (EuclideanSpace.single i (1:ℝ)))^2) := by
  let C := ∑ i : Fin dim,(A (EuclideanSpace.single i (1:ℝ)))^2
  have hC : 0≤C := Finset.sum_nonneg fun _ _=>sq_nonneg _
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hC]
  simpa [Real.norm_eq_abs,sq_abs,mul_comm] using derivative_bound x A

theorem euclidean_dual_coord_convergence (A : ℕ→Point dim→L[ℝ]ℝ) (B : Point dim→L[ℝ]ℝ)
    (h : ∀ i : Fin dim,Tendsto (fun n=>A n (EuclideanSpace.single i (1:ℝ))) atTop
      (𝓝 (B (EuclideanSpace.single i (1:ℝ))))) :
    Tendsto A atTop (𝓝 B) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Tendsto (fun n=>∑ i : Fin dim,((A n-B) (EuclideanSpace.single i (1:ℝ)))^2) atTop (𝓝 0) := by
    have H' := tendsto_finset_sum (Finset.univ : Finset (Fin dim)) (fun i _ =>
      (((h i).sub (tendsto_const_nhds (x:=B (EuclideanSpace.single i (1:ℝ))))).pow 2))
    simpa only [ContinuousLinearMap.sub_apply,sub_self,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero] using H'
  have H' : Tendsto (fun n=>Real.sqrt (∑ i : Fin dim,((A n-B) (EuclideanSpace.single i (1:ℝ)))^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp H
  exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>euclidean_dual_norm_upper (A n-B)) H'

theorem hausdorff_gauge_fderiv (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (x : Point dim) (hδ : DifferentiableAt ℝ (radialGauge K c) x)
    (hδn : ∀ n,DifferentiableAt ℝ (radialGauge (D n) c) x) :
    Tendsto (fun n=>fderiv ℝ (radialGauge (D n) c) x)
      atTop (𝓝 (fderiv ℝ (radialGauge K c) x)) :=
  euclidean_dual_coord_convergence _ _ (fun i=>hausdorff_gauge_directional D K hc hcn h x (EuclideanSpace.single i 1) hδ hδn)
#print axioms euclidean_dual_norm_upper
#print axioms euclidean_dual_coord_convergence
#print axioms hausdorff_gauge_fderiv
end RobinFull
