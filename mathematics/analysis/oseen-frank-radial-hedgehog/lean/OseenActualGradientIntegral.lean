import OseenActualBoundedGradient
open Real MeasureTheory Set Filter
noncomputable section
namespace OseenRecovery

theorem frobSq_nonneg (J:Fin 3→Fin 3→ℝ) : 0≤frobSq J := by
  unfold frobSq vdot
  nlinarith only [sq_nonneg (J 0 0),sq_nonneg (J 0 1),sq_nonneg (J 0 2),sq_nonneg (J 1 0),sq_nonneg (J 1 1),sq_nonneg (J 1 2),sq_nonneg (J 2 0),sq_nonneg (J 2 1),sq_nonneg (J 2 2)]

theorem measurableCartGradient (T γ l0 l r r0 N:ℝ) : Measurable (fun y=>frobSq (Jcart T γ l0 l r r0 N y)) := by
  have h (i j:Fin 3):Measurable (fun y=>Jcart T γ l0 l r r0 N y i j) := by
    unfold Jcart linearMatrix
    exact (measurable_pi_apply i).comp ((show Continuous (fun L : Vec3→L[ℝ]Vec3 => L (Pi.single j (1:ℝ))) from by fun_prop).measurable.comp (measurable_fderiv ℝ _))
  unfold frobSq vdot
  fun_prop

theorem actualGradientSquareIntegrable (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (fun y=>frobSq (Jcart T γ l0 l r r0 N y)) euclideanUnitBall volume := by
  obtain ⟨M,hM,hm⟩:=boundedActualGradient T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have hi : IntegrableOn (fun x=>M/4*(4*Real.exp (-(x 0))*Real.sin (x 1))) chartDomain volume := chartPenaltyIntegrable.const_mul _
  have h' : IntegrableOn (fun x=>|(chartDerivative x).det| • frobSq (Jcart T γ l0 l r r0 N (chartMap x))) chartDomain volume := by
    apply hi.mono'
    · apply Measurable.aestronglyMeasurable
      have hdet : Measurable (fun x=>|(chartDerivative x).det|) := by rw [show (fun x=>|(chartDerivative x).det|)=(fun x=>|-(Real.exp (-(x 0)))^3*Real.sin (x 1)|) by funext x; rw [chartDerivativeDet]]; fun_prop
      exact hdet.smul ((measurableCartGradient T γ l0 l r r0 N).comp chart_contDiff.continuous.measurable)
    · filter_upwards [aeRegularChart T γ l0 l r r0] with x hx
      have hs:0≤Real.sin (x 1) := (Real.sin_pos_of_pos_of_lt_pi hx.1.2.1 hx.1.2.2.1).le
      have hG := cartGradientFactor T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
      have hb := (le_abs_self _).trans (hm (x 0) hx.1.1 (x 1))
      rw [←hG] at hb
      rw [chartDerivativeDet,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) hs),smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hs) (frobSq_nonneg _))]
      calc
        _ = (Real.exp (-(x 0))*Real.sin (x 1))*((Real.exp (-(x 0)))^2*frobSq (Jcart T γ l0 l r r0 N (chartMap x))) := by ring
        _ ≤ (Real.exp (-(x 0))*Real.sin (x 1))*M := mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) hs)
        _ = _ := by ring
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume chartDomain_measurable
    (fun x _=>(chart_hasFDerivAt x).hasFDerivWithinAt) chartMap_injOn (fun y=>frobSq (Jcart T γ l0 l r r0 N y))).2 h'
  exact IntegrableOn.congr_set_ae hI chartImage_ae_ball.symm

#print axioms actualGradientSquareIntegrable
end OseenRecovery
