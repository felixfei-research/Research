import KleinGordonRaySourceContinuity
import KleinGordonVolterraStep

open scoped ENNReal NNReal
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem rayInverse_even_zero (p : ℂ) (t a : ℝ) (ha : 0<a) (ht : a≤t) (hp : p.im≠0) (v : Wiener)
    (n : ℤ) (hn : n%2≠1) : rayInverseCLM p t a ha ht hp v n=0 := by
  rw [rayInverseCLM_apply,rayInverseMultiplier,if_neg hn,zero_mul]

/-- For the concrete causal nonlinear history, not an arbitrary supplied
forcing or kernel, the true Volterra equation has a unique continuous solution
on a sufficiently short nonreal ray segment. -/
theorem actual_history_volterra_step (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hgc : Causal g)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hreg : ∀ x, x≠0→x≠a→ContinuousAt g x)
    (p : ℂ) (hp : p.im≠0) (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L)
    (hsize : b-a≤L) (hb : ∀ t∈Icc 0 L, ‖g t‖≤L)
    (hcoef : ∀ n, ‖c n‖≤L^(n+1))
    (hsmall : (∑' n,rayEnvelope L n)*(b-a)^2*rayBound p a<1) :
    ∃! G : RayFunctions a b, ∀ t : Icc a b,
      G t=rayNonlinear c g t+∫ s in a..t,wienerConvolution (rayDerivativeKernel c g ((t:ℝ)-s))
        (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp
          (G (clampInterval a b hab s))) := by
  let K : C(ℝ,Wiener) := ⟨rayDerivativeKernel c g,actual_rayKernel_continuous g hg hgc a hreg c L hL hcoef⟩
  let B : RayFunctions a b := ⟨fun t=>rayNonlinear c g t,
    (actual_rayNonlinear_continuous g hg hgc a hreg c L hL hcoef).comp continuous_subtype_val⟩
  have hnon : 0≤∑' n,rayEnvelope L n := tsum_nonneg (rayEnvelope_nonnegative L hL)
  have hK : ∀ w : ℝ, |w|≤b-a→‖K w‖≤(∑' n,rayEnvelope L n)*|w| := by
    intro w hw
    change ‖rayDerivativeKernel c g w‖≤_
    by_cases hwneg : w<0
    · rw [rayDerivativeKernel_causal c g hgc _ hwneg,norm_zero]
      positivity
    · have hw0 := le_of_not_gt hwneg
      rw [abs_of_nonneg hw0] at hw ⊢
      exact (actual_ray_kernel_linear_bound g hg hgc c L hL hb hcoef w ⟨hw0,hw.trans hsize⟩).trans_eq (mul_comm _ _)
  exact actual_ray_volterra_step p a b ha hab hp K _ hnon hK hsmall B

theorem actual_history_volterra_step_of_kernel_bound (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hgc : Causal g)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hreg : ∀ x, x≠0→x≠a→ContinuousAt g x)
    (p : ℂ) (hp : p.im≠0) (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L)
    (hcoef : ∀ n, ‖c n‖≤L^(n+1))
    (C : ℝ) (hC : 0≤C) (hK : ∀ w:ℝ, |w|≤b-a→‖rayDerivativeKernel c g w‖≤C*|w|)
    (hsmall : C*(b-a)^2*rayBound p a<1) :
    ∃! G : RayFunctions a b, ∀ t : Icc a b,
      G t=rayNonlinear c g t+∫ s in a..t,wienerConvolution (rayDerivativeKernel c g ((t:ℝ)-s))
        (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp
          (G (clampInterval a b hab s))) := by
  let K : C(ℝ,Wiener) := ⟨rayDerivativeKernel c g,actual_rayKernel_continuous g hg hgc a hreg c L hL hcoef⟩
  let B : RayFunctions a b := ⟨fun t=>rayNonlinear c g t,
    (actual_rayNonlinear_continuous g hg hgc a hreg c L hL hcoef).comp continuous_subtype_val⟩
  exact actual_ray_volterra_step p a b ha hab hp K C hC hK hsmall B

end KGActual

#print axioms KGActual.actual_history_volterra_step
#print axioms KGActual.actual_history_volterra_step_of_kernel_bound
