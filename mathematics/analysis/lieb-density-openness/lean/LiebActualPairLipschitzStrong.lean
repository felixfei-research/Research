import LiebActualRegularizedBContinuous

/-! A fixed jointly Lipschitz scalar map sends strongly convergent
L² pairs to strong L² values, provided its images are in L². -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem actual_two_input_energy_bound (L a b u v : ℝ) (hL : 0≤L)
    (h : |u-v|≤L*(|a|+|b|)) : (u-v)^2≤2*L^2*a^2+2*L^2*b^2 := by
  have h1 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL (add_nonneg (abs_nonneg _) (abs_nonneg _)))).mpr h
  rw [sq_abs,mul_pow] at h1
  have h2 : (|a|+|b|)^2≤2*a^2+2*b^2 := by nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
  exact h1.trans (h3.trans_eq (by ring))

theorem actual_lipschitz_pair_L2_strong (A : ℝ→ℝ→ℝ) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ r s r' s',|A r s-A r' s'|≤L*(|r-r'|+|s-s'|))
    (r s : ℕ→X→ℝ) (r0 s0 : X→ℝ)
    (hR : ∀ n,Integrable (fun x=>(r n x-r0 x)^2) μ)
    (hS : ∀ n,Integrable (fun x=>(s n x-s0 x)^2) μ)
    (hA : ∀ n,Integrable (fun x=>(A (r n x) (s n x)-A (r0 x) (s0 x))^2) μ)
    (hRL : Tendsto (fun n=>∫ x,(r n x-r0 x)^2 ∂μ) atTop (𝓝 0))
    (hSL : Tendsto (fun n=>∫ x,(s n x-s0 x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(A (r n x) (s n x)-A (r0 x) (s0 x))^2 ∂μ) atTop (𝓝 0) := by
  have hb n : (∫ x,(A (r n x) (s n x)-A (r0 x) (s0 x))^2 ∂μ)≤
      2*L^2*(∫ x,(r n x-r0 x)^2 ∂μ)+2*L^2*(∫ x,(s n x-s0 x)^2 ∂μ) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((hR n).const_mul _) ((hS n).const_mul _)]
    apply integral_mono (hA n) (((hR n).const_mul _).add ((hS n).const_mul _))
    intro x
    exact actual_two_input_energy_bound L _ _ _ _ hL (hLip _ _ _ _)
  exact squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) hb
    (by simpa only [mul_zero,add_zero] using (hRL.const_mul (2*L^2)).add (hSL.const_mul (2*L^2)))
#print axioms actual_two_input_energy_bound
#print axioms actual_lipschitz_pair_L2_strong
end LiebFiniteSpinSewing
