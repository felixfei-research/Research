import KleinGordonHolomorphicSegmentDerivative

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- Leibniz rule for a holomorphic segment with moving endpoint and an
additional holomorphic parameter. The variation of the path is integrated
exactly by parts; no bound on the unwanted path derivative is required. -/
theorem holomorphic_moving_endpoint_derivative (D : Set ℂ) (hD : IsOpen D) (hconv : Convex ℝ D)
    (a : ℂ) (ha : a∈D) (Ψ : ℂ × ℂ → Wiener)
    (hΨ : ∀ w∈D,∀ v∈D,AnalyticAt ℂ Ψ (w,v)) :
    ∀ w∈D, HasDerivAt (fun w=>∫ t : ℝ in 0..1,(w-a) • Ψ (w,complexSegment a w (t:ℂ)))
      (Ψ (w,w)+∫ t : ℝ in 0..1,(w-a) • fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) (1,0)) w := by
  let v : ℂ × ℂ→ℂ := fun z=>complexSegment a z.1 z.2
  let F : ℂ × ℂ→Wiener := fun z=>(z.1-a) • Ψ (z.1,v z)
  have hseg (w : ℂ) (hw : w∈D) (t : ℝ) (ht : t∈Icc 0 1) : complexSegment a w (t:ℂ)∈D := by
    have h : complexSegment a w (t:ℂ)=(1-t) • a+t • w := by
      rw [complexSegment,Complex.real_smul,Complex.real_smul];push_cast;ring
    rw [h]
    exact hconv ha hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hF : ∀ w∈D,∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ F (w,(t:ℂ)) := by
    intro w hw t ht
    have hfst : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.1) (w,(t:ℂ)) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.2) (w,(t:ℂ)) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hv : AnalyticAt ℂ v (w,(t:ℂ)) := by unfold v complexSegment;exact analyticAt_const.add (hsnd.mul (hfst.sub analyticAt_const))
    have hp := hfst.prod hv
    have hg : AnalyticAt ℂ (fun z:ℂ × ℂ=>Ψ (z.1,v z)) (w,(t:ℂ)) :=
      AnalyticAt.comp (g:=Ψ) (f:=fun z:ℂ × ℂ=>(z.1,v z)) (hΨ w hw _ (hseg w hw t ht)) hp
    exact (hfst.sub analyticAt_const).smul hg
  intro w hw
  have h := jointAnalytic_segment_integral_hasDerivAt D hD F hF w hw
  let H : ℝ→Wiener := fun t=>((t:ℂ)) • Ψ (w,complexSegment a w (t:ℂ))
  let D1 : ℝ→Wiener := fun t=>fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) (1,0)
  let D2 : ℝ→Wiener := fun t=>fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) (0,1)
  let H' : ℝ→Wiener := fun t=>Ψ (w,complexSegment a w (t:ℂ)) + ((t:ℂ)*(w-a)) • D2 t
  have hH' : ∀ t∈Icc (0:ℝ) 1,HasDerivAt H (H' t) t := by
    intro t ht
    let u : ℂ→Wiener := fun z=>z • Ψ (w,complexSegment a w z)
    have hp : HasDerivAt (fun z:ℂ=>(w,complexSegment a w z)) (0,w-a) (t:ℂ) :=
      (hasDerivAt_const _ w).prodMk (show HasDerivAt (complexSegment a w) (w-a) (t:ℂ) from by
        unfold complexSegment
        simpa only [zero_add,one_mul] using (hasDerivAt_const (t:ℂ) a).add ((hasDerivAt_id (t:ℂ)).mul_const (w-a)))
    have hψ := (hΨ w hw _ (hseg w hw t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) hp
    have hD2 : fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) (0,w-a)=(w-a) • D2 t := by
      rw [show (0,w-a)=(w-a) • ((0,1):ℂ × ℂ) by ext <;> simp]
      exact map_smul _ _ _
    rw [hD2] at hψ
    have hu := (hasDerivAt_id (t:ℂ)).smul hψ
    have hu' : HasDerivAt u (H' t) (t:ℂ) := by
      apply hu.congr_deriv
      simp only [H',one_smul,smul_smul,id_eq,Function.comp_apply]
      ac_rfl
    have h := hu'.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    simpa [H,u,Complex.ofRealCLM_apply] using h
  have hCont : ContinuousOn (fun t:ℝ=>Ψ (w,complexSegment a w (t:ℂ))) (Icc 0 1) := by
    intro t ht
    have hC : Continuous (fun t:ℝ=>(w,complexSegment a w (t:ℂ))) := by unfold complexSegment;fun_prop
    exact (ContinuousAt.comp (f:=fun t:ℝ=>(w,complexSegment a w (t:ℂ))) (g:=Ψ) (x:=t)
      (hΨ w hw _ (hseg w hw t ht)).continuousAt hC.continuousAt).continuousWithinAt
  have hDC (k : ℂ × ℂ) : ContinuousOn (fun t:ℝ=>fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) k) (Icc 0 1) := by
    intro t ht
    have hC : Continuous (fun t:ℝ=>(w,complexSegment a w (t:ℂ))) := by unfold complexSegment;fun_prop
    have hd : ContinuousAt (fderiv ℂ Ψ) (w,complexSegment a w (t:ℂ)) :=
      (hΨ w hw _ (hseg w hw t ht)).fderiv.continuousAt
    exact ((ContinuousAt.comp (f:=fun t:ℝ=>(w,complexSegment a w (t:ℂ))) (g:=fderiv ℂ Ψ) (x:=t)
      hd hC.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have hHc : ContinuousOn H' (Icc 0 1) := hCont.add ((Complex.continuous_ofReal.mul continuous_const).continuousOn.smul (hDC _))
  have hHInt : IntervalIntegrable H' volume 0 1 := by rw [←uIcc_of_le zero_le_one] at hHc;exact hHc.intervalIntegrable
  have hInt : (∫ t in 0..1,H' t)=Ψ (w,w) := by
    have hder : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt H (H' t) t := by rw [uIcc_of_le zero_le_one];exact hH'
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hHInt
    simpa [H,complexSegment] using hFTC
  have hFDer (t : ℝ) (ht : t∈Icc 0 1) :
      fderiv ℂ F (w,(t:ℂ)) (1,0)=H' t+(w-a) • D1 t := by
    let f : ℂ→Wiener := fun z=>F (z,(t:ℂ))
    have hfd := (hF w hw t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_id w).prodMk (hasDerivAt_const w (t:ℂ)))
    have hp : HasDerivAt (fun z:ℂ=>(z,complexSegment a z (t:ℂ))) (1,(t:ℂ)) w := by
      refine (hasDerivAt_id w).prodMk ?_
      exact ((hasDerivAt_const w a).add ((hasDerivAt_id w).sub (hasDerivAt_const w a) |>.const_mul (t:ℂ))).congr_deriv (by ring)
    have hψ := (hΨ w hw _ (hseg w hw t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt w hp
    have hD : fderiv ℂ Ψ (w,complexSegment a w (t:ℂ)) (1,(t:ℂ))=D1 t+(t:ℂ) • D2 t := by
      rw [show (1,(t:ℂ))=((1,0):ℂ × ℂ)+(t:ℂ) • ((0,1):ℂ × ℂ) by ext <;> simp,map_add,map_smul]
    rw [hD] at hψ
    have hf' := ((hasDerivAt_id w).sub (hasDerivAt_const w a)).smul hψ
    have hF0 : HasDerivAt f (fderiv ℂ F (w,(t:ℂ)) (1,0)) w := hfd
    have hF1 : HasDerivAt f (H' t+(w-a) • D1 t) w := by
      apply hf'.congr_deriv
      simp only [sub_zero,one_smul,smul_add,smul_smul,H']
      change (w-a) • D1 t+((w-a)*(t:ℂ)) • D2 t+Ψ (w,complexSegment a w (t:ℂ)) = Ψ (w,complexSegment a w (t:ℂ))+((t:ℂ)*(w-a)) • D2 t+(w-a) • D1 t
      rw [mul_comm (w-a) (t:ℂ)]
      ac_rfl
    exact hF0.unique hF1
  have hD1c : ContinuousOn (fun t:ℝ=>(w-a) • D1 t) (Icc 0 1) := continuousOn_const.smul (hDC _)
  have hD1i : IntervalIntegrable (fun t:ℝ=>(w-a) • D1 t) volume 0 1 := by rw [←uIcc_of_le zero_le_one] at hD1c;exact hD1c.intervalIntegrable
  have hEq : (∫ t : ℝ in 0..1,fderiv ℂ F (w,(t:ℂ)) (1,0))=
      Ψ (w,w)+∫ t : ℝ in 0..1,(w-a) • D1 t := by
    calc
      _ = ∫ t : ℝ in 0..1,H' t+(w-a) • D1 t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        exact hFDer
      _ = _ := by rw [intervalIntegral.integral_add hHInt hD1i,hInt]
  rw [←hEq]
  exact h

end KGActual
#print axioms KGActual.holomorphic_moving_endpoint_derivative
