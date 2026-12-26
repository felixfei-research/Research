import KleinGordonRayGlue

open scoped ENNReal NNReal
open MeasureTheory Set intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- A finite, real-parameter ray segment solving every mode of the actual
nonlinear Borel equation, with the stored continuation by zero outside it. -/
structure RayState (c : ℕ→ℂ) (p : ℂ) (a : ℝ) (g : ℝ→Wiener) : Prop where
  bounded : BoundedIntegrable g
  causal : Causal g
  cutoff : ∀ t>a,g t=0
  continuous : ContinuousOn g (Icc 0 a)
  odd : RayOdd g
  equation : ∀ t∈Icc 0 a,∀ n : ℤ, ((p*(t:ℂ))^2-((n:ℂ)^2-1))*g t n=rayNonlinear c g t n

theorem rayNonlinear_agreeThrough (c : ℕ→ℂ) (f g : ℝ→Wiener) (a : ℝ)
    (hf : Causal f) (hg : Causal g) (he : AgreeThrough f g a) : AgreeThrough (rayNonlinear c f) (rayNonlinear c g) a := by
  intro t ht
  unfold rayNonlinear
  apply tsum_congr
  intro n
  rw [rayFold_agreeThrough f g a hf hg he _ t ht]

/-- Actual nonlinear continuation on a real nonreal-direction ray, with
matching endpoints and a verified equation for all modes on the enlarged
segment. The short-step hypothesis uses only the old history and explicit
coefficient majorant; no bound or continuity on an unknown new solution
is assumed. -/
theorem actual_nonlinear_ray_extension_of_kernel_bound (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (g : ℝ→Wiener) (hg : RayState c p a g)
    (L : ℝ) (hL : 1≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (hodd : ∀ n, ¬Odd (n+3)→c n=0)
    (C : ℝ) (hC : 0≤C) (hK : ∀ w:ℝ,|w|≤b-a→‖rayDerivativeKernel c g w‖≤C*|w|)
    (hsmall : C*(b-a)^2*rayBound p a<1) :
    ∃ f : ℝ→Wiener, RayState c p b f ∧ AgreeThrough f g a := by
  have hreg := rayHistory_continuous_away_endpoints g a hg.causal hg.continuous
  have hhist : rayHistory g a=g := by
    funext s
    by_cases hs : s≤a
    · rw [rayHistory,indicator_of_mem (show s∈Iic a from hs)]
    · rw [rayHistory,indicator_of_notMem (show s∉Iic a from hs),hg.cutoff s (lt_of_not_ge hs)]
  rw [hhist] at hreg
  obtain ⟨G,hG,_⟩ := actual_history_volterra_step_of_kernel_bound g hg.bounded hg.causal a b ha hab hreg p hp c L hL hcoef C hC hK hsmall
  let v : RayFunctions a b := ⟨fun t=>rayInverseCLM p t a ha t.2.1 hp (G t),
    (rayInverse_continuous p a b ha hab hp).clm_apply G.continuous⟩
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have hGa : G ta=rayNonlinear c g a := by
    have h := hG ta
    change G ta=rayNonlinear c g a+∫ s in a..a,_ at h
    simpa using h
  have hvA : v ta=g a := by
    ext n
    change rayInverseCLM p a a ha le_rfl hp (G ta) n=g a n
    rw [hGa]
    by_cases hn : n%2=1
    · rw [rayInverseCLM_apply,←hg.equation a ⟨ha.le,le_rfl⟩ n,←mul_assoc,mul_comm (rayInverseMultiplier (p*(a:ℂ)) n)]
      rw [rayInverseMultiplier_exact p a ha hp n hn,one_mul]
    · rw [rayInverse_even_zero p a a ha le_rfl hp _ n hn,hg.odd a n hn]
  have hvOdd : ∀ t,WienerParity (v t) 1 := by
    intro t n hn
    exact rayInverse_even_zero p t a ha t.2.1 hp (G t) n hn
  let f := extendRay g a b hab v
  have hfB := extendRay_boundedIntegrable g a b hab v hg.bounded
  have hfC := extendRay_causal g a b hab ha.le v hg.causal
  have hfO := extendRay_odd g a b hab v hg.odd hvOdd
  have hfA := extendRay_old g a b hab v
  have hfS := extendRay_step g a b hab v hg.cutoff hvA
  have hfH : rayHistory f a=g := extendRay_history_eq g a b hab v hg.cutoff
  have hfEqOld := rayNonlinear_agreeThrough c f g a hfC hg.causal hfA
  obtain ⟨hi,F0,hF0,hfb⟩ := hfB
  let M := max L (max F0 b)
  have hM : 1≤M := hL.trans (le_max_left _ _)
  have hFM : F0≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hbM : b≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hLM : L≤M := le_max_left _ _
  have hcoefM : ∀ n,‖c n‖≤M^(n+1) :=
    fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLM _)
  have hbound : ∀ t∈Icc 0 M, ‖f t‖≤M := fun t _=>(hfb t).trans hFM
  have hGactual : ∀ t : Icc a b, rayNonlinear c f t=G t := by
    intro t
    have htM : (t:ℝ)∈Icc a M := ⟨t.2.1,t.2.2.trans hbM⟩
    have hsplit := actual_ray_known_history_forcing f ⟨hi,F0,hF0,hfb⟩ hfC a M ha.le hM hbound c hcoefM t htM (t.2.2.trans hb2)
    rw [hfH] at hsplit
    rw [hsplit,hG t]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs' : s∈Icc a b := ⟨hs.1,hs.2.trans t.2.2⟩
    have hfs : f s=v ⟨s,hs'⟩ := hfS ⟨s,hs'⟩
    dsimp only
    rw [hfs,clampInterval_of_mem a b hab s hs',wienerConvolution_comm]
    rfl
  refine ⟨f,⟨⟨hi,F0,hF0,hfb⟩,hfC,extendRay_zero_after g a b hab v hg.cutoff,
    extendRay_continuous g a b hab v hg.continuous hg.cutoff hvA,hfO,?_⟩,hfA⟩
  intro t ht n
  by_cases hta : t≤a
  · have hfo : f t=g t := hfA t hta
    rw [hfo,hfEqOld t hta]
    exact hg.equation t ⟨ht.1,hta⟩ n
  · have hta' : t∈Icc a b := ⟨le_of_not_ge hta,ht.2⟩
    let tt : Icc a b := ⟨t,hta'⟩
    by_cases hn : n%2=1
    · have hsol : ((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=G tt n := by
        rw [show f t=v tt from hfS tt]
        exact rayInverseCLM_exact p t a ha hta'.1 hp (G tt) n hn
      rw [hsol,←hGactual tt]
    · rw [hfO t n hn,mul_zero]
      have hs := actual_rayNonlinear_odd f ⟨hi,F0,hF0,hfb⟩ hfC hfO c hodd M hM hbound hcoefM t ⟨ht.1,ht.2.trans hbM⟩ n hn
      rw [hs]

/-- A direct old-data factorial envelope supplies the short-step bound. -/
theorem actual_nonlinear_ray_extension (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (g : ℝ→Wiener) (hg : RayState c p a g)
    (L : ℝ) (hL : 1≤L) (hsize : b-a≤L) (hgL : ∀ t∈Icc 0 L,‖g t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (hodd : ∀ n, ¬Odd (n+3)→c n=0)
    (hsmall : (∑' n,rayEnvelope L n)*(b-a)^2*rayBound p a<1) :
    ∃ f : ℝ→Wiener, RayState c p b f ∧ AgreeThrough f g a := by
  let C := ∑' n,rayEnvelope L n
  have hC : 0≤C := tsum_nonneg (rayEnvelope_nonnegative L hL)
  have hk : ∀ w : ℝ, |w|≤b-a→‖rayDerivativeKernel c g w‖≤C*|w| := by
    intro w hw
    by_cases hwneg : w<0
    · rw [rayDerivativeKernel_causal c g hg.causal _ hwneg,norm_zero]
      positivity
    · have hw0 := le_of_not_gt hwneg
      rw [abs_of_nonneg hw0] at hw ⊢
      exact (actual_ray_kernel_linear_bound g hg.bounded hg.causal c L hL hgL hcoef w ⟨hw0,hw.trans hsize⟩).trans_eq (mul_comm _ _)
  exact actual_nonlinear_ray_extension_of_kernel_bound c p hp a b ha hab hb2 g hg L hL hcoef hodd C hC hk hsmall

end KGActual

#print axioms KGActual.actual_nonlinear_ray_extension_of_kernel_bound
#print axioms KGActual.actual_nonlinear_ray_extension
