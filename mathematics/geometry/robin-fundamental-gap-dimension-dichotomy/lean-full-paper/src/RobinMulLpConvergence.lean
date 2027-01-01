import RobinBoundedMulLp
import RobinAmbientCutConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
set_option maxHeartbeats 800000
theorem robin_mul_Lp_tendsto (m : Measure X) (a : ℕ→X→ℝ) (b : X→ℝ)
    (ha : ∀ n,AEStronglyMeasurable (a n) m) (hb : AEStronglyMeasurable b m)
    (C : ℝ) (hC : 0≤C) (hA : ∀ n,∀ᵐ z ∂m,|a n z|≤C) (hB : ∀ᵐ z ∂m,|b z|≤C)
    (h : ∀ᵐ z ∂m,Tendsto (fun n=>a n z) atTop (𝓝 (b z))) (u : Lp ℝ 2 m) :
    Tendsto (fun n=>robinMulLp m (a n) (ha n) C hC (hA n) u) atTop (𝓝 (robinMulLp m b hb C hC hB u)) := by
  let F:=fun n z=>(a n z-b z)*u z
  have hF (n : ℕ) : AEStronglyMeasurable (fun z=>(F n z)^2) m :=
    (((ha n).sub hb).mul (Lp.aestronglyMeasurable u)).pow 2
  have hI := ((Lp.memLp u).integrable_sq.const_mul ((2*C)^2))
  have hBound (n : ℕ) : ∀ᵐ z ∂m,‖F n z^2‖≤(2*C)^2*(u z)^2 := by
    filter_upwards [hA n,hB] with z hz hw
    have H : |a n z-b z|≤2*C := (abs_sub_le (a n z) 0 (b z)).trans (by simpa using (show |a n z|+|b z|≤2*C by linarith))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),show F n z^2=(a n z-b z)^2*(u z)^2 by dsimp [F]; ring]
    exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2) (sq_nonneg _)
  have hL : ∀ᵐ z ∂m,Tendsto (fun n=>(F n z)^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [h] with z hz
    simpa [F] using (((hz.sub (tendsto_const_nhds (x:=b z))).mul (tendsto_const_nhds (x:=u z))).pow 2)
  have H := tendsto_integral_of_dominated_convergence (μ:=m) (F:=fun n z=>(F n z)^2) (f:=fun _=>0)
    (fun z=>(2*C)^2*(u z)^2) hF hI hBound hL
  have he (n : ℕ) : ‖robinMulLp m (a n) (ha n) C hC (hA n) u-robinMulLp m b hb C hC hB u‖^2=∫ z,(F n z)^2 ∂m := by
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (robinMulLp m (a n) (ha n) C hC (hA n) u) (robinMulLp m b hb C hC hB u),
      robin_mul_ae m (a n) (ha n) C hC (hA n) u,robin_mul_ae m b hb C hC hB u] with z h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3]
    dsimp [F]
    ring
  simp_rw [←he,integral_zero] at H
  have H' := Real.continuous_sqrt.continuousAt.tendsto.comp H
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H'
#print axioms robin_mul_Lp_tendsto
end RobinFull
