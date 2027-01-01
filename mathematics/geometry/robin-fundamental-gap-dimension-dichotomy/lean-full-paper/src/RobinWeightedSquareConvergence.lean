import RobinMulLpConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
set_option maxHeartbeats 700000
theorem weighted_square_integrable (μ : Measure X) (ψ : Lp ℝ 2 μ) {a V : X→ℝ}
    (ha : AEStronglyMeasurable a μ) (hV : AEStronglyMeasurable V μ)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (haB : ∀ᵐ z ∂μ,|a z|≤A) (hVB : ∀ᵐ z ∂μ,|V z|≤B) :
    Integrable (fun z=>V z*(a z*ψ z)^2) μ := by
  have hI := ((Lp.memLp ψ).integrable_sq.const_mul (B*A^2))
  apply hI.mono' (hV.mul ((ha.mul (Lp.aestronglyMeasurable ψ)).pow 2))
  filter_upwards [haB,hVB] with z hz hv
  change ‖V z*(a z*ψ z)^2‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (a z*ψ z)),mul_pow]
  have hz' : (a z)^2≤A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  calc
    _≤B*(A^2*(ψ z)^2) := mul_le_mul hv (mul_le_mul_of_nonneg_right hz' (sq_nonneg _)) (by positivity) hB
    _=_:=by ring
theorem weighted_square_tendsto (μ : Measure X) (ψ : Lp ℝ 2 μ)
    (a : ℕ→X→ℝ) (b V : X→ℝ) (ha : ∀ n,AEStronglyMeasurable (a n) μ) (hb : AEStronglyMeasurable b μ)
    (hV : AEStronglyMeasurable V μ) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hAb : ∀ n,∀ᵐ z ∂μ,|a n z|≤A) (hBb : ∀ᵐ z ∂μ,|b z|≤A) (hVB : ∀ᵐ z ∂μ,|V z|≤B)
    (h : ∀ᵐ z ∂μ,Tendsto (fun n=>a n z) atTop (𝓝 (b z))) :
    Tendsto (fun n=>∫ z,V z*(a n z*ψ z)^2 ∂μ) atTop (𝓝 (∫ z,V z*(b z*ψ z)^2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z=>B*A^2*(ψ z)^2)
  · exact fun n=>(hV.mul (((ha n).mul (Lp.aestronglyMeasurable ψ)).pow 2))
  · exact (Lp.memLp ψ).integrable_sq.const_mul _
  · intro n
    filter_upwards [hAb n,hVB] with z hz hv
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (a n z*ψ z)),mul_pow]
    have hz' : (a n z)^2≤A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
    calc
      _≤B*(A^2*(ψ z)^2) := mul_le_mul hv (mul_le_mul_of_nonneg_right hz' (sq_nonneg _)) (by positivity) hB
      _=_:=by ring
  · filter_upwards [h] with z hz
    exact (tendsto_const_nhds (x:=V z)).mul ((hz.mul (tendsto_const_nhds (x:=ψ z))).pow 2)
#print axioms weighted_square_integrable
#print axioms weighted_square_tendsto
end RobinFull
