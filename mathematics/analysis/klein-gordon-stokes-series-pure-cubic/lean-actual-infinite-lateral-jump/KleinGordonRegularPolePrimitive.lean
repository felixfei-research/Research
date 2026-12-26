import KleinGordonPrimitiveArcIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1900000

noncomputable def regularPoleKernel (z : ℂ) (R : Wiener) (w : ℂ) : Wiener :=
  ∫ t : ℝ in 0..1,(-z*Complex.exp (-z*((t:ℂ)*w))) • R

theorem regularPoleKernel_analytic (z : ℂ) (R : Wiener) : AnalyticOnNhd ℂ (regularPoleKernel z R) univ := by
  let F : ℂ × ℂ→Wiener := fun p=>(-z*Complex.exp (-z*(p.2*p.1))) • R
  have hF : ∀ w∈(univ:Set ℂ),∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ F (w,(t:ℂ)) := by
    intro w hw t ht
    have hfst : AnalyticAt ℂ (fun p:ℂ × ℂ=>p.1) (w,(t:ℂ)) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun p:ℂ × ℂ=>p.2) (w,(t:ℂ)) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    exact (analyticAt_const.mul ((analyticAt_const.mul (hsnd.mul hfst)).cexp')).smul analyticAt_const
  exact jointAnalytic_segment_integral_analytic univ isOpen_univ F hF

/-- The entire correction kernel represents exactly (exp(-zw)-1)/w
away from zero. This removes the regular part of the exponential pole
globally, without an unproved holomorphic division at the origin. -/
theorem regularPoleKernel_exact (z w : ℂ) (R : Wiener) (hw : w≠0) :
    regularPoleKernel z R w=((w⁻¹)*(Complex.exp (-z*w)-1)) • R := by
  let g : ℝ→Wiener := fun t=>Complex.exp (-z*((t:ℂ)*w)) • R
  let g' : ℝ→Wiener := fun t=>((-z*w)*Complex.exp (-z*((t:ℂ)*w))) • R
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    let v : ℂ→Wiener := fun t=>Complex.exp (-z*(t*w)) • R
    have harg : HasDerivAt (fun t:ℂ=>-z*(t*w)) (-z*w) (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const w).const_mul (-z)
    have he := (Complex.hasDerivAt_exp (-z*((t:ℂ)*w))).comp (t:ℂ) harg
    have hv : HasDerivAt v (g' t) (t:ℂ) := by
      apply (he.smul (hasDerivAt_const _ R)).congr_deriv
      simp only [smul_zero,zero_add,add_zero,g']
      congr 1
      ring
    have h := hv.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    simpa [g,v,Complex.ofRealCLM_apply] using h
  have hgc : Continuous g' := by unfold g';fun_prop
  have hInt : IntervalIntegrable g' volume 0 1 := hgc.intervalIntegrable _ _
  have hFTC : (∫ t in 0..1,g' t)=g 1-g 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) hInt
  have he : w • regularPoleKernel z R w=(Complex.exp (-z*w)-1) • R := by
    unfold regularPoleKernel
    rw [←intervalIntegral.integral_smul]
    calc
      _ = ∫ t in 0..1,g' t := by
        apply intervalIntegral.integral_congr
        intro t _
        change w • ((-z*Complex.exp (-z*((t:ℂ)*w))) • R)=_
        simp only [g',smul_smul]
        congr 1
        ring
      _ = _ := by rw [hFTC];simp [g,sub_smul]
  have h := congrArg (fun v:Wiener=>w⁻¹ • v) he
  simpa only [smul_smul,inv_mul_cancel₀ hw,one_smul] using h

noncomputable def regularPolePrimitive (z : ℂ) (R : Wiener) (w : ℂ) : Wiener :=
  ∫ t : ℝ in 0..1,w • regularPoleKernel z R ((t:ℂ)*w)

theorem regularPolePrimitive_hasDerivAt (z : ℂ) (R : Wiener) (w : ℂ) :
    HasDerivAt (regularPolePrimitive z R) (regularPoleKernel z R w) w := by
  have h := holomorphic_star_shaped_primitive univ isOpen_univ 0 (fun _ _ _ _=>mem_univ _) (regularPoleKernel z R) (regularPoleKernel_analytic z R) w (mem_univ w)
  simpa only [regularPolePrimitive,complexSegment,sub_zero,zero_add] using h

noncomputable def normalizedRemainderPrimitive (U : ℂ→Wiener) (z : ℂ) (R : Wiener) (p : ℂ) : Wiener :=
  let μ : ℂ := (firstOddResonance:ℂ)
  Complex.exp (z*μ) • truncatedBorelLaplace U z p-Complex.log (μ-p) • R-regularPolePrimitive z R (p-μ)

/-- On the actual first slit, removing the explicit log pole primitive
and entire exponential correction leaves precisely the normalized
Laplace-weighted logarithmic remainder. -/
theorem actual_normalized_remainder_primitive_deriv (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (z : ℂ) (R : Wiener) (p : ℂ) (hp : p∈FirstOpenDomain) (hs : (firstOddResonance:ℂ)-p∈Complex.slitPlane) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let μ : ℂ := (firstOddResonance:ℂ)
    HasDerivAt (normalizedRemainderPrimitive U z R)
      (Complex.exp (-z*(p-μ)) • (U p-(p-μ)⁻¹ • R)) p := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let μ : ℂ := (firstOddResonance:ℂ)
  have h0 : p-μ≠0 := by
    intro h
    exact (Complex.slitPlane_ne_zero hs) (by rw [←neg_sub,h,neg_zero])
  have hP : HasDerivAt (truncatedBorelLaplace U z) (Complex.exp (-z*p) • U p) p :=
    actual_borel_laplace_primitive c C q hc3 hC hq hc z p hp
  have hLog : HasDerivAt (fun p:ℂ=>Complex.log (μ-p)) (p-μ)⁻¹ p := by
    have h := (Complex.hasDerivAt_log hs).comp p ((hasDerivAt_const p μ).sub (hasDerivAt_id p))
    apply h.congr_deriv
    change (μ-p)⁻¹*(0-1)=(p-μ)⁻¹
    rw [zero_sub,mul_neg,mul_one,←neg_sub p μ,inv_neg,neg_neg]
  have hReg := (regularPolePrimitive_hasDerivAt z R (p-μ)).scomp p ((hasDerivAt_id p).sub (hasDerivAt_const p μ))
  have h := ((hP.const_smul (Complex.exp (z*μ))).sub (hLog.smul (hasDerivAt_const p R))).sub hReg
  apply h.congr_deriv
  simp only [sub_zero,one_smul,smul_zero,add_zero,zero_add,smul_smul,←Complex.exp_add]
  rw [show z*μ+(-z*p)= -z*(p-μ) by ring,regularPoleKernel_exact z _ R h0]
  simp only [smul_sub,smul_smul,mul_sub,mul_one,sub_smul]
  let E := Complex.exp (-z*p - -z*μ)
  change E • U p-(p-μ)⁻¹ • R-(((p-μ)⁻¹*E) • R-(p-μ)⁻¹ • R) = E • U p-(E*(p-μ)⁻¹) • R
  rw [mul_comm E ((p-μ)⁻¹)]
  abel

end KGActual
#print axioms KGActual.regularPoleKernel_exact
#print axioms KGActual.actual_normalized_remainder_primitive_deriv
