import RobinAmbientCut
import EndoCompactNormMax
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem ambient_cut_fixed_strong (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : BulkL2 A.carrier) :
    Tendsto (fun n=>ambientCut (D n) A u) atTop (𝓝 (ambientCut D₀ A u)) := by
  let F : ℕ→Point dim→ℝ := fun n z=>(ambientIndicator (D n) z-ambientIndicator D₀ z)*u z
  have hF (n : ℕ) : AEStronglyMeasurable (fun z=>(F n z)^2) (BulkMeasure A.carrier) :=
    (((ambient_indicator_measurable (D n)).aestronglyMeasurable.sub (ambient_indicator_measurable D₀).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)).pow 2
  have hB (n : ℕ) (z : Point dim) : ‖(F n z)^2‖≤4*(u z)^2 := by
    have h := (abs_sub (ambientIndicator (D n) z) (ambientIndicator D₀ z)).trans
      (add_le_add (ambient_indicator_bound (D n) z) (ambient_indicator_bound D₀ z))
    have H := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at H
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (F n z))]
    dsimp [F]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by convert H using 1 <;> norm_num) (sq_nonneg _)
  have hL : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>(F n z)^2) atTop (𝓝 0) := by
    filter_upwards [hD] with z hz
    simpa only [F,sub_self,zero_mul,zero_pow (by norm_num : 2≠0)] using
      ((hz.sub (tendsto_const_nhds (x:=ambientIndicator D₀ z))).mul (tendsto_const_nhds (x:=u z))).pow 2
  have hI := ((Lp.memLp u).integrable_sq.const_mul (4:ℝ))
  have h := tendsto_integral_of_dominated_convergence (μ:=BulkMeasure A.carrier)
    (F:=fun n z=>(F n z)^2) (f:=fun _=>0) (fun z=>4*(u z)^2) hF hI (fun n=>ae_of_all _ (hB n)) hL
  have he (n : ℕ) : ‖ambientCut (D n) A u-ambientCut D₀ A u‖^2=∫ z,(F n z)^2 ∂BulkMeasure A.carrier := by
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ambientCut (D n) A u) (ambientCut D₀ A u),
      ambient_cut_ae (D n) A u,ambient_cut_ae D₀ A u] with z h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3]
    unfold F ambientIndicator
    by_cases hD1 : z ∈ (D n).carrier <;> by_cases hD2 : z∈D₀.carrier <;> simp [hD1,hD2]
  simp_rw [←he,integral_zero] at h
  have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have heq : (Real.sqrt ∘ fun n=>‖ambientCut (D n) A u-ambientCut D₀ A u‖^2)=
      fun n=>‖ambientCut (D n) A u-ambientCut D₀ A u‖ :=
    funext (fun n=>Real.sqrt_sq (norm_nonneg _))
  simpa only [heq,Real.sqrt_zero] using h'
#print axioms ambient_cut_fixed_strong
end RobinFull
