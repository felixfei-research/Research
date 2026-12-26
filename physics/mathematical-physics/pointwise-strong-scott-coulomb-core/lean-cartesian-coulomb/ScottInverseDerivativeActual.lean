import ScottBandSpectralGraph
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 1500000

-- Work directly with the positive inverse phase and the dominated-integral
-- derivative theorem (the same general principle as mathlib's FourierTransformDeriv).
def inversePhase (k x:Space d):ℂ:=Complex.exp ((↑(2*Real.pi*⟪k,x⟫_ℝ):ℂ)*I)

def invDerivativeWeight (f:Space d→E)(k:Space d):Space d→L[ℝ] E:=
  (2*Real.pi*I:ℂ) • (innerSL ℝ k).smulRight (f k)

theorem inverse_phase_norm (k x:Space d):‖inversePhase k x‖=1:=
  Complex.norm_exp_ofReal_mul_I _

theorem inverse_phase_continuous (x:Space d):Continuous (fun k=>inversePhase k x):=by
  unfold inversePhase;fun_prop

theorem inv_weight_ae_measurable {f:Space d→E}(hf:AEStronglyMeasurable f volume):
    AEStronglyMeasurable (invDerivativeWeight f) volume:=by
  unfold invDerivativeWeight
  apply AEStronglyMeasurable.const_smul'
  have h0:Continuous (fun p:(Space d→L[ℝ] ℝ)×E=>p.1.smulRight p.2):=
    (ContinuousLinearMap.smulRightL ℝ (Space d) E).continuous₂
  have h1:AEStronglyMeasurable (fun k:Space d=>(innerSL ℝ k,f k)) volume:=
    (innerSL ℝ).continuous.aestronglyMeasurable.prodMk hf
  exact (h0.comp_aestronglyMeasurable h1 :)

theorem inv_weight_norm_le (f:Space d→E)(k:Space d):
    ‖invDerivativeWeight f k‖≤(2*Real.pi)*‖k‖*‖f k‖:=by
  have hn:‖innerSL ℝ k‖≤‖k‖:=((innerSL ℝ).le_opNorm k).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜:=ℝ) (E:=Space d)) (norm_nonneg k))
  unfold invDerivativeWeight
  rw [norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_two,ContinuousLinearMap.norm_smulRight_apply]
  calc
    _≤(2*Real.pi)*(‖k‖*‖f k‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (by positivity)
    _=_:=by ring

theorem inv_weight_integrable (f:Space d→E)(hi:Integrable f)
    (hm:Integrable (fun k=>‖k‖*‖f k‖)):Integrable (invDerivativeWeight f):=by
  apply (hm.const_mul (2*Real.pi)).mono' (inv_weight_ae_measurable hi.1)
  filter_upwards [] with k
  exact (inv_weight_norm_le f k).trans_eq (by ring)

theorem inv_weight_first_moment (f:Space d→E)(hi:Integrable f)
    (h2:Integrable (fun k=>‖k‖^2*‖f k‖)):
    Integrable (fun k=>‖k‖*‖invDerivativeWeight f k‖):=by
  apply (h2.const_mul (2*Real.pi)).mono'
    (continuous_norm.aestronglyMeasurable.mul (inv_weight_ae_measurable hi.1).norm)
  filter_upwards [] with k
  change ‖‖k‖*‖invDerivativeWeight f k‖‖≤(2*Real.pi)*(‖k‖^2*‖f k‖)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _≤‖k‖*((2*Real.pi)*‖k‖*‖f k‖):=mul_le_mul_of_nonneg_left (inv_weight_norm_le f k) (norm_nonneg _)
    _=_:=by ring

theorem inverse_phase_kernel_hasFDerivAt (f:Space d→E)(k x:Space d):
    HasFDerivAt (fun y=>inversePhase k y • f k)
      (inversePhase k x • invDerivativeWeight f k) x:=by
  let A:Space d→L[ℝ] ℂ := (2*Real.pi*I:ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ k))
  have he:inversePhase k=fun y=>Complex.exp (A y):=by
    funext y
    unfold inversePhase A
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
      smul_eq_mul,innerSL_apply]
    push_cast
    ring
  rw [he]
  convert (A.hasFDerivAt.cexp.smul_const (f k)) using 1
  ext e
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,invDerivativeWeight,A,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul,innerSL_apply]
  rw [show (⟪k,e⟫_ℝ • f k)=(↑⟪k,e⟫_ℝ:ℂ) • f k from rfl]
  simp only [smul_smul]

theorem inverse_kernel_integrable (f:Space d→E)(hf:Integrable f)(x:Space d):
    Integrable (fun k=>inversePhase k x • f k):=by
  apply hf.norm.mono' ((inverse_phase_continuous x).aestronglyMeasurable.smul hf.1)
  filter_upwards [] with k
  rw [norm_smul,inverse_phase_norm,one_mul]

/-- Genuine Fréchet differentiation of the inverse Fourier integral with
first-moment majorant. No distributional derivative is assumed. -/
theorem inverse_hilbert_hasFDerivAt (f:Space d→E)(hi:Integrable f)
    (hm:Integrable (fun k=>‖k‖*‖f k‖))(x:Space d):
    HasFDerivAt (𝓕⁻ f) (𝓕⁻ (invDerivativeWeight f) x) x:=by
  let F:=fun y k=>inversePhase k y • f k
  let F':=fun y k=>inversePhase k y • invDerivativeWeight f k
  have h0(y:Space d):Integrable (F y) volume:=inverse_kernel_integrable f hi y
  have h1:∀ᶠ y in 𝓝 x,AEStronglyMeasurable (F y) volume:=Eventually.of_forall (fun y=>(h0 y).1)
  have h3:AEStronglyMeasurable (F' x) volume:=
    (inverse_phase_continuous x).aestronglyMeasurable.smul (inv_weight_ae_measurable hi.1)
  have h4:∀ᵐ k ∂volume,∀ y∈Metric.ball x 1,‖F' y k‖≤(2*Real.pi)*(‖k‖*‖f k‖):=by
    filter_upwards [] with k
    intro y hy
    change ‖inversePhase k y • invDerivativeWeight f k‖≤_
    rw [norm_smul,inverse_phase_norm,one_mul]
    exact (inv_weight_norm_le f k).trans_eq (by ring)
  have h5:=hm.const_mul (2*Real.pi)
  have h6:∀ᵐ k ∂volume,∀ y∈Metric.ball x 1,HasFDerivAt (fun z=>F z k) (F' y k) y:=
    ae_of_all _ (fun k y _=>inverse_phase_kernel_hasFDerivAt f k y)
  have h:=hasFDerivAt_integral_of_dominated_of_fderiv_le one_pos h1 (h0 x) h3 h4 h5 h6
  convert h using 1
  · funext y
    rw [Real.fourierIntegralInv_eq'];rfl
  · rw [Real.fourierIntegralInv_eq'];rfl

theorem inverse_fderiv_eq (f:Space d→E)(hi:Integrable f)(hm:Integrable (fun k=>‖k‖*‖f k‖)):
    fderiv ℝ (𝓕⁻ f)=𝓕⁻ (invDerivativeWeight f):=by
  funext x;exact (inverse_hilbert_hasFDerivAt f hi hm x).fderiv

theorem inverse_continuous (f:Space d→E)(hi:Integrable f):Continuous (𝓕⁻ f):=by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by change Continuous (fun p:Space d×Space d=>-(⟪p.1,p.2⟫_ℝ));fun_prop) hi

theorem inverse_contDiff_two (f:Space d→E)(hi:Integrable f)
    (h1:Integrable (fun k=>‖k‖*‖f k‖))(h2:Integrable (fun k=>‖k‖^2*‖f k‖)):
    ContDiff ℝ 2 (𝓕⁻ f):=by
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun x=>(inverse_hilbert_hasFDerivAt f hi h1 x).differentiableAt,by simp,?_⟩
  rw [inverse_fderiv_eq f hi h1,contDiff_one_iff_fderiv]
  have hI:=inv_weight_integrable f hi h1
  have hm:=inv_weight_first_moment f hi h2
  refine ⟨fun x=>(inverse_hilbert_hasFDerivAt _ hI hm x).differentiableAt,?_⟩
  rw [inverse_fderiv_eq _ hI hm]
  exact inverse_continuous _ (inv_weight_integrable _ hI hm)

end
end ScottKinetic
#print axioms ScottKinetic.inverse_hilbert_hasFDerivAt
#print axioms ScottKinetic.inverse_contDiff_two
