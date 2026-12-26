import KleinGordonNonlinearRayExtension

open scoped ENNReal NNReal
open MeasureTheory Set
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem rayKernel_agreeThrough (c : ℕ→ℂ) (f g : ℝ→Wiener) (a : ℝ)
    (hf : Causal f) (hg : Causal g) (he : AgreeThrough f g a) :
    AgreeThrough (rayDerivativeKernel c f) (rayDerivativeKernel c g) a := by
  intro t ht
  unfold rayDerivativeKernel
  apply tsum_congr
  intro n
  rw [rayFold_agreeThrough f g a hf hg he _ t ht]

theorem rayBound_antitone (p : ℂ) (a s : ℝ) (ha : 0<a) (hs : a≤s) :
    rayBound p s≤rayBound p a := by
  unfold rayBound
  by_cases hp : |p.im| * ‖p‖=0
  · simp [hp]
  · have hp0 : 0 < |p.im| * ‖p‖ := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    apply one_div_le_one_div_of_le (by positivity)
    gcongr

/-- A fixed positive step size is sufficient along the entire real ray:
the derivative kernel at a short lag only uses the original seed segment,
so no bound on later forcing amplitudes is needed to keep stepping. -/
theorem actual_uniform_ray_step (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a0 : ℝ) (ha0 : 0<a0) (seed : ℝ→Wiener) (hseed : RayState c p a0 seed)
    (L : ℝ) (hL : 1≤L) (hseedL : ∀ t∈Icc 0 L, ‖seed t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (hodd : ∀ n, ¬Odd (n+3)→c n=0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℝ, a0≤a→∀ g : ℝ→Wiener,RayState c p a g→AgreeThrough g seed a0→
      ∃ f : ℝ→Wiener,RayState c p (a+δ) f ∧ AgreeThrough f g a := by
  let C := ∑' n,rayEnvelope L n
  have hC : 0≤C := tsum_nonneg (rayEnvelope_nonnegative L hL)
  have hR : 0≤rayBound p a0 := by unfold rayBound;positivity
  let J := C*rayBound p a0
  have hJ : 0≤J := mul_nonneg hC hR
  let δ := min a0 (min 1 (1/(1+J)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδa : δ≤a0 := min_le_left _ _
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδJ : δ≤1/(1+J) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro a ha g hg hgs
  have ha' : 0<a := ha0.trans_le ha
  have hhab : a≤a+δ := by linarith
  have hb2 : a+δ≤2*a := by linarith [hδa.trans ha]
  have hK : ∀ w : ℝ, |w|≤a+δ-a→‖rayDerivativeKernel c g w‖≤C*|w| := by
    intro w hw
    by_cases hneg : w<0
    · rw [rayDerivativeKernel_causal c g hg.causal _ hneg,norm_zero]
      positivity
    · have hw0 := le_of_not_gt hneg
      rw [abs_of_nonneg hw0] at hw ⊢
      have hwa : w≤a0 := by linarith [hδa]
      have hwL : w≤L := by linarith
      rw [rayKernel_agreeThrough c g seed a0 hg.causal hseed.causal hgs w hwa]
      exact (actual_ray_kernel_linear_bound seed hseed.bounded hseed.causal c L hL hseedL hcoef w ⟨hw0,hwL⟩).trans_eq (mul_comm _ _)
  have hRmono := rayBound_antitone p a0 a ha0 ha
  have hsmall : C*(a+δ-a)^2*rayBound p a<1 := by
    rw [show a+δ-a=δ by ring]
    calc
      _ ≤ C*δ^2*rayBound p a0 := mul_le_mul_of_nonneg_left hRmono (by positivity)
      _ = J*δ^2 := by dsimp [J];ring
      _ ≤ J*δ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]) hJ
      _ ≤ J*(1/(1+J)) := mul_le_mul_of_nonneg_left hδJ hJ
      _ < 1 := by
        rw [←mul_div_assoc,mul_one]
        exact (div_lt_one (by linarith : 0<1+J)).2 (by linarith)
  exact actual_nonlinear_ray_extension_of_kernel_bound c p hp a (a+δ) ha' hhab hb2 g hg L hL hcoef hodd C hC hK hsmall

end KGActual

#print axioms KGActual.actual_uniform_ray_step
