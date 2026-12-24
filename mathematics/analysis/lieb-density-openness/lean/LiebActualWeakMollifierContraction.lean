import LiebActualLemma4ClassExports

/-! A normalized compact bump acts contractively on arbitrary L²
Hilbert fields, not only continuous or compactly supported fields.
A literal weighted variance calculation and actual convolution
Fubini prove the bound, with no Sobolev smoothing hypothesis. -/
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {E H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume:Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_mollify_arbitrary_smooth (g:E→H) (hg:MemLp g 2) (r:ℝ) (hr:0<r) :
    ContDiff ℝ ∞ (actualMollify r hr g) :=
  (actualSmoothBump r hr).hasCompactSupport_normed.contDiff_convolution_left _
    (actualSmoothBump r hr).contDiff_normed (hg.locallyIntegrable (by norm_num))

theorem actual_mollify_integrand_integrable (g:E→H) (hg:MemLp g 2) (r:ℝ) (hr:0<r) (x:E) :
    Integrable (fun t=>(actualSmoothBump r hr : ContDiffBump (0:E)).normed volume t • g (x-t)) := by
  exact (actualSmoothBump r hr).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    (actualSmoothBump r hr).continuous_normed (hg.locallyIntegrable (by norm_num)) x

theorem actual_mollify_pointwise_variance (g:E→H) (hg:MemLp g 2) (r:ℝ) (hr:0<r) (x:E) :
    ‖actualMollify r hr g x‖^2≤
      ∫ t,(actualSmoothBump r hr : ContDiffBump (0:E)).normed volume t*‖g (x-t)‖^2 := by
  let B : ContDiffBump (0:E):=actualSmoothBump r hr
  let k:=B.normed volume
  let v t:=k t • g (x-t)
  let a:=actualMollify r hr g x
  have hv:Integrable v:=actual_mollify_integrand_integrable g hg r hr x
  have hS:Integrable (fun t=>k t*‖g (x-t)‖^2) :=
    (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).comp_sub_left x).bdd_mul
      B.continuous_normed.aestronglyMeasurable (B.hasCompactSupport_normed.exists_bound_of_continuous B.continuous_normed)
  have hi:Integrable k:=B.integrable_normed
  have hK:(∫ t,k t)=1:=B.integral_normed
  have ha:(∫ t,v t)=a:=rfl
  have hL:Integrable (fun t=>inner ℝ a (v t)):=(innerSL ℝ a).integrable_comp hv
  have hInner:(∫ t,inner ℝ a (v t))=‖a‖^2 := by
    change (∫ t,(innerSL ℝ a) (v t))=_
    rw [(innerSL ℝ a).integral_comp_comm hv,ha]
    exact real_inner_self_eq_norm_sq _
  have hI:Integrable (fun t=>k t*‖a‖^2) := hi.mul_const _
  have hE (t:E):k t*‖g (x-t)-a‖^2=k t*‖g (x-t)‖^2-2*inner ℝ a (v t)+k t*‖a‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm a (g (x-t))]
    simp only [v,inner_smul_right]
    ring
  have hNonneg : 0≤∫ t,k t*‖g (x-t)-a‖^2 := integral_nonneg fun t=>mul_nonneg (B.nonneg_normed t) (sq_nonneg _)
  simp_rw [hE] at hNonneg
  let L1 (t:E):=k t*‖g (x-t)‖^2
  let L2 (t:E):=2*inner ℝ a (v t)
  let L3 (t:E):=k t*‖a‖^2
  change 0≤∫ t,(L1-L2) t+L3 t at hNonneg
  have hAdd : (∫ t,(L1-L2) t+L3 t)=(∫ t,(L1-L2) t)+(∫ t,L3 t) :=
    integral_add (μ:=volume) (show Integrable (L1-L2) from hS.sub (hL.const_mul 2)) (show Integrable L3 from hI)
  rw [hAdd] at hNonneg
  change 0≤(∫ t,L1 t-L2 t)+(∫ t,L3 t) at hNonneg
  have hSub : (∫ t,L1 t-L2 t)=(∫ t,L1 t)-(∫ t,L2 t) :=
    integral_sub (μ:=volume) (show Integrable L1 from hS) (show Integrable L2 from hL.const_mul 2)
  rw [hSub] at hNonneg
  change 0≤(∫ t,k t*‖g (x-t)‖^2)-(∫ t,2*inner ℝ a (v t))+(∫ t,k t*‖a‖^2) at hNonneg
  rw [integral_const_mul,hInner,integral_mul_const,hK,one_mul] at hNonneg
  linarith only [hNonneg]

theorem actual_mollify_arbitrary_L2_contraction (g:E→H) (hg:MemLp g 2) (r:ℝ) (hr:0<r) :
    MemLp (actualMollify r hr g) 2 ∧
    (∫ x,‖actualMollify r hr g x‖^2)≤∫ x,‖g x‖^2 := by
  let B:ContDiffBump (0:E):=actualSmoothBump r hr
  let k:=B.normed volume
  let v (x:E):ℝ := ∫ t,k t*‖g (x-t)‖^2
  have hgI:Integrable (fun x=>‖g x‖^2):=(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hkI:Integrable k:=B.integrable_normed
  have hV:Integrable v := hkI.integrable_convolution (lsmul ℝ ℝ) hgI
  have hMeas: AEStronglyMeasurable (fun x=>‖actualMollify r hr g x‖^2) volume :=
    ((actual_mollify_arbitrary_smooth g hg r hr).continuous.norm.pow 2).aestronglyMeasurable
  have hA (x:E):‖actualMollify r hr g x‖^2≤v x:=actual_mollify_pointwise_variance g hg r hr x
  have hVI:Integrable (fun x=>‖actualMollify r hr g x‖^2) := hV.mono' hMeas
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hA x)
  have hm := (memLp_two_iff_integrable_sq_norm (actual_mollify_arbitrary_smooth g hg r hr).continuous.aestronglyMeasurable).mpr hVI
  refine ⟨hm,(integral_mono hVI hV hA).trans_eq ?_⟩
  change (∫ x,(k ⋆[lsmul ℝ ℝ,volume] (fun y=>‖g y‖^2)) x)=_
  rw [integral_convolution _ hkI hgI,show (∫ t,k t)=1 from B.integral_normed]
  simp

#print axioms actual_mollify_arbitrary_smooth
#print axioms actual_mollify_integrand_integrable
#print axioms actual_mollify_pointwise_variance
#print axioms actual_mollify_arbitrary_L2_contraction
end LiebFiniteSpinSewing
