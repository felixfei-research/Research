import KleinGordonActualLaplaceTail

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2200000

/-- A holomorphic primitive on an open set star-shaped about a fixed anchor.
It is the actual straight-segment integral, verified by differentiated
Bochner integral and the fundamental theorem along the segment. -/
theorem holomorphic_star_shaped_primitive (D : Set ℂ) (hD : IsOpen D) (a : ℂ)
    (hseg : ∀ z∈D,∀ t∈Icc (0:ℝ) 1,complexSegment a z (t:ℂ)∈D)
    (F : ℂ→Wiener) (hF : AnalyticOnNhd ℂ F D) :
    ∀ w∈D,HasDerivAt (fun w=>∫ t : ℝ in 0..1,(w-a) • F (complexSegment a w (t:ℂ))) (F w) w := by
  let v : ℂ × ℂ→ℂ := fun z=>complexSegment a z.1 z.2
  let Q : ℂ × ℂ→Wiener := fun z=>(z.1-a) • F (v z)
  have hQ : ∀ w∈D,∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ Q (w,(t:ℂ)) := by
    intro w hw t ht
    have hfst : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.1) (w,(t:ℂ)) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.2) (w,(t:ℂ)) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hv : AnalyticAt ℂ v (w,(t:ℂ)) := by unfold v complexSegment;exact analyticAt_const.add (hsnd.mul (hfst.sub analyticAt_const))
    have hQF : AnalyticAt ℂ (fun z:ℂ × ℂ=>F (v z)) (w,(t:ℂ)) :=
      AnalyticAt.comp (g:=F) (f:=v) (hF _ (hseg w hw t ht)) hv
    exact (hfst.sub analyticAt_const).smul hQF
  intro w hw
  have hd := jointAnalytic_segment_integral_hasDerivAt D hD Q hQ w hw
  let H : ℝ→Wiener := fun t=>(t:ℂ) • F (complexSegment a w (t:ℂ))
  let H' : ℝ→Wiener := fun t=>F (complexSegment a w (t:ℂ))+((t:ℂ)*(w-a)) • deriv F (complexSegment a w (t:ℂ))
  have hH' : ∀ t∈Icc (0:ℝ) 1,HasDerivAt H (H' t) t := by
    intro t ht
    let u : ℂ→Wiener := fun z=>z • F (complexSegment a w z)
    have hp : HasDerivAt (complexSegment a w) (w-a) (t:ℂ) := by
      unfold complexSegment
      simpa only [zero_add,one_mul] using (hasDerivAt_const (t:ℂ) a).add ((hasDerivAt_id (t:ℂ)).mul_const (w-a))
    have hF0 : HasDerivAt F (deriv F (complexSegment a w (t:ℂ))) (complexSegment a w (t:ℂ)) :=
      (hF _ (hseg w hw t ht)).differentiableAt.hasDerivAt
    have hcomp := hF0.scomp (t:ℂ) hp
    have h := (hasDerivAt_id (t:ℂ)).smul hcomp
    have hu : HasDerivAt u (H' t) (t:ℂ) := by
      apply h.congr_deriv
      simp only [H',one_smul,smul_smul,id_eq,Function.comp_apply]
      ac_rfl
    have he := hu.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    simpa [H,u,Complex.ofRealCLM_apply] using he
  have hPc : Continuous (fun t:ℝ=>complexSegment a w (t:ℂ)) := by unfold complexSegment;fun_prop
  have hFc : ContinuousOn (fun t:ℝ=>F (complexSegment a w (t:ℂ))) (Icc 0 1) := hF.continuousOn.comp hPc.continuousOn (fun t ht=>hseg w hw t ht)
  have hFd : ContinuousOn (fun t:ℝ=>deriv F (complexSegment a w (t:ℂ))) (Icc 0 1) := by
    intro t ht
    exact (ContinuousAt.comp (f:=fun t:ℝ=>complexSegment a w (t:ℂ)) (g:=deriv F) (x:=t) (hF _ (hseg w hw t ht)).deriv.continuousAt hPc.continuousAt).continuousWithinAt
  have hHc : ContinuousOn H' (Icc 0 1) := hFc.add ((Complex.continuous_ofReal.mul continuous_const).continuousOn.smul hFd)
  have hHInt : IntervalIntegrable H' volume 0 1 := by rw [←uIcc_of_le zero_le_one] at hHc;exact hHc.intervalIntegrable
  have hInt : (∫ t in 0..1,H' t)=F w := by
    have hh : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt H (H' t) t := by rw [uIcc_of_le zero_le_one];exact hH'
    simpa [H,complexSegment] using intervalIntegral.integral_eq_sub_of_hasDerivAt hh hHInt
  have hEq (t : ℝ) (ht : t∈Icc 0 1) : fderiv ℂ Q (w,(t:ℂ)) (1,0)=H' t := by
    have h0 := (hQ w hw t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_id w).prodMk (hasDerivAt_const w (t:ℂ)))
    have hp : HasDerivAt (fun z:ℂ=>complexSegment a z (t:ℂ)) (t:ℂ) w := by
      exact ((hasDerivAt_const w a).add ((hasDerivAt_id w).sub (hasDerivAt_const w a) |>.const_mul (t:ℂ))).congr_deriv (by ring)
    have hF0 : HasDerivAt F (deriv F (complexSegment a w (t:ℂ))) (complexSegment a w (t:ℂ)) :=
      (hF _ (hseg w hw t ht)).differentiableAt.hasDerivAt
    have h1 := ((hasDerivAt_id w).sub (hasDerivAt_const w a)).smul (hF0.scomp w hp)
    apply h0.unique
    apply h1.congr_deriv
    simp only [sub_zero,one_smul,smul_smul,Function.comp_apply,H']
    change ((w-a)*(t:ℂ)) • deriv F (complexSegment a w (t:ℂ)) + F (complexSegment a w (t:ℂ)) = _
    rw [mul_comm (w-a),add_comm]
  have hI : (∫ t : ℝ in 0..1,fderiv ℂ Q (w,(t:ℂ)) (1,0))=F w := by
    rw [←hInt]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact hEq
  rw [←hI]
  exact hd

/-- Truncated genuine Borel-Laplace integrals are one primitive across
the combined first disk and both nonreal domains. This is the exact
contour-deformation mechanism, not an assumed analytic continuation. -/
theorem actual_borel_laplace_primitive (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (z : ℂ) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∀ w∈FirstOpenDomain,
      HasDerivAt (fun w=>∫ t : ℝ in 0..1,w • (Complex.exp (-z*((t:ℂ)*w)) • U ((t:ℂ)*w)))
        (Complex.exp (-z*w) • U w) w := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let F : ℂ→Wiener := fun w=>Complex.exp (-z*w) • U w
  have hD : IsOpen FirstOpenDomain := by
    change IsOpen ({p : ℂ | p.im≠0} ∪ {p : ℂ | ‖p‖<firstOddResonance})
    exact (isOpen_ne.preimage Complex.continuous_im).union (isOpen_lt continuous_norm continuous_const)
  have hseg : ∀ w∈FirstOpenDomain,∀ t∈Icc (0:ℝ) 1,complexSegment 0 w (t:ℂ)∈FirstOpenDomain := by
    intro w hw t ht
    rw [show complexSegment 0 w (t:ℂ)=(t:ℂ)*w by simp [complexSegment]]
    by_cases h0 : t=0
    · subst t;right;simp;linarith [firstOddResonance_range.1]
    rcases hw with hn|hd
    · left
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero h0 hn
    · right
      change ‖w‖<firstOddResonance at hd
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hd
  have hF : AnalyticOnNhd ℂ F FirstOpenDomain := by
    intro w hw
    have hU := diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc w hw
    exact ((analyticAt_const.mul analyticAt_id).cexp').smul hU
  change ∀ w∈FirstOpenDomain,HasDerivAt (fun w=>∫ t : ℝ in 0..1,w • (Complex.exp (-z*((t:ℂ)*w)) • U ((t:ℂ)*w))) (Complex.exp (-z*w) • U w) w
  intro w hw
  have h := holomorphic_star_shaped_primitive FirstOpenDomain hD 0 hseg F hF w hw
  simpa only [sub_zero,complexSegment,zero_add,F] using h

end KGActual
#print axioms KGActual.actual_borel_laplace_primitive
