import KleinGordonClockwisePoleArc
import KleinGordonBorelLaplacePrimitive

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2300000

noncomputable def truncatedBorelLaplace (U : ℂ→Wiener) (z w : ℂ) : Wiener :=
  ∫ t : ℝ in 0..1,w • (Complex.exp (-z*((t:ℂ)*w)) • U ((t:ℂ)*w))

/-- The genuine clockwise circular detour is exactly the normalized
difference of the actual truncated Borel-Laplace ray primitive at its
two endpoints, without any unspecified contour deformation. -/
theorem actual_truncated_laplace_clockwise_arc_identity (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1/2) (α : ℝ) (hα : 0≤α) (hαπ : α<Real.pi) (z : ℂ) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let P := truncatedBorelLaplace U z
    let μ : ℂ := (firstOddResonance:ℂ)
    (∫ θ : ℝ in -α..α,normalizedClockwiseArc U ρ z (θ:ℂ))=
      Complex.exp (z*μ) • (P (resonanceCirclePoint ρ (-α))-P (resonanceCirclePoint ρ α)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let P := truncatedBorelLaplace U z
  let μ : ℂ := (firstOddResonance:ℂ)
  let p : ℂ→ℂ := fun θ=>resonancePoint ((Real.log ρ:ℂ)+Complex.I*θ)
  let H : ℝ→Wiener := fun θ=>-(Complex.exp (z*μ) • P (p (θ:ℂ)))
  let h : ℝ→Wiener := fun θ=>normalizedClockwiseArc U ρ z (θ:ℂ)
  have hd (θ : ℝ) (hθ : θ∈Icc (-α) α) : p (θ:ℂ)∈FirstOpenDomain := by
    let w := (Real.log ρ:ℂ)+Complex.I*(θ:ℂ)
    have hw : w∈resonanceLogStrip (1/2) := by
      refine ⟨?_,?_⟩
      · have he : w.re=Real.log ρ := by simp [w,Complex.add_re,Complex.mul_re]
        rw [he];exact Real.log_lt_log hρ hρ1
      · have he : w.im=θ := by simp [w,Complex.add_im,Complex.mul_im]
        rw [he,abs_lt];exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
    exact (resonancePoint_domain (1/2) (by norm_num) (by linarith [firstOddResonance_range.1]) _ hw).1
  have hp (θ : ℝ) : HasDerivAt p (Complex.I*(p (θ:ℂ)-μ)) (θ:ℂ) := by
    have hg := (hasDerivAt_const (θ:ℂ) (Real.log ρ:ℂ)).add ((hasDerivAt_id (θ:ℂ)).const_mul Complex.I)
    have hexp := (Complex.hasDerivAt_exp ((Real.log ρ:ℂ)+Complex.I*(θ:ℂ))).comp (θ:ℂ) hg
    have hP := (hasDerivAt_const (θ:ℂ) μ).sub hexp
    apply hP.congr_deriv
    simp only [mul_one,zero_add,zero_sub,p,resonancePoint,μ]
    ring
  have hD (θ : ℝ) (hθ : θ∈Icc (-α) α) : HasDerivAt H (h θ) θ := by
    have hP0 : HasDerivAt P (Complex.exp (-z*p (θ:ℂ)) • U (p (θ:ℂ))) (p (θ:ℂ)) :=
      actual_borel_laplace_primitive c C q hc3 hC hq hc z _ (hd θ hθ)
    have hP := hP0.scomp (θ:ℂ) (hp θ)
    have hScaled := (hP.const_smul (Complex.exp (z*μ))).neg
    have H0 : HasDerivAt (fun θ:ℂ=>-(Complex.exp (z*μ) • P (p θ))) (h θ) (θ:ℂ) := by
      apply hScaled.congr_deriv
      change -(Complex.exp (z*μ) • ((Complex.I*(p (θ:ℂ)-μ)) • (Complex.exp (-z*p (θ:ℂ)) • U (p (θ:ℂ)))))=
        (-Complex.I) • (Complex.exp (-z*(p (θ:ℂ)-μ)) • ((p (θ:ℂ)-μ) • U (p (θ:ℂ))))
      simp only [smul_smul]
      rw [←neg_smul]
      congr 1
      rw [show -z*(p (θ:ℂ)-μ)=z*μ+(-z*p (θ:ℂ)) by ring,Complex.exp_add]
      ring
    have he := H0.complexToReal_fderiv'.comp_hasDerivAt θ Complex.ofRealCLM.hasDerivAt
    simpa [H,Complex.ofRealCLM_apply] using he
  have hcP : Continuous (fun θ:ℝ=>p (θ:ℂ)) := by unfold p resonancePoint;fun_prop
  have hC : ContinuousOn h (Icc (-α) α) := by
    intro θ hθ
    have hu : ContinuousAt U (p (θ:ℂ)) := (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (hd θ hθ)).continuousAt
    have hUc := ContinuousAt.comp (f:=fun θ:ℝ=>p (θ:ℂ)) (g:=U) (x:=θ) hu hcP.continuousAt
    have hE : Continuous (fun θ:ℝ=>Complex.exp (-z*(p (θ:ℂ)-μ))) := Complex.continuous_exp.comp (continuous_const.mul (hcP.sub continuous_const))
    exact (continuousAt_const.smul (hE.continuousAt.smul ((hcP.sub continuous_const).continuousAt.smul hUc))).continuousWithinAt
  have hle : -α≤α := by linarith
  have hi : IntervalIntegrable h volume (-α) α := by rw [←uIcc_of_le hle] at hC;exact hC.intervalIntegrable
  have hFTC : (∫ θ in -α..α,h θ)=H α-H (-α) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hle]
    exact hD
  change (∫ θ in -α..α,h θ)=_
  rw [hFTC]
  change -(Complex.exp (z*μ) • P (p (α:ℂ))) - -(Complex.exp (z*μ) • P (p ((-α:ℝ):ℂ))) =
    Complex.exp (z*μ) • (P (p ((-α:ℝ):ℂ))-P (p (α:ℂ)))
  rw [smul_sub]
  abel

end KGActual
#print axioms KGActual.actual_truncated_laplace_clockwise_arc_identity
