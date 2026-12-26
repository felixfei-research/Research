import LondonActualAtomicOddGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]


def londonGroundField (δ:ℝ)(x:E):E:=londonRegK δ x • x
def londonGroundFieldGrad (δ:ℝ)(v x:E):E:=
  londonRegK δ x • v-((londonRegK δ x)^3*inner ℝ v x) • x

lemma london_ground_field_derivative {δ:ℝ}(hδ:0<δ)(v x:E):
    HasFDerivAt (fun u:E=>inner ℝ v (londonGroundField δ u)) (innerSL ℝ (londonGroundFieldGrad δ v x)) x:=by
  have hK:=london_reg_k_derivative hδ x
  have hL:HasFDerivAt (fun u:E=>inner ℝ v u) (innerSL ℝ v) x:=(innerSL ℝ v).hasFDerivAt
  convert hK.mul hL using 1
  · funext u;unfold londonGroundField;rw [real_inner_smul_right]; rfl
  · ext z
    unfold londonGroundFieldGrad
    simp [real_inner_smul_left]
    ring

lemma london_ground_field_cont {δ:ℝ}(hδ:0<δ)(v:E):
    Continuous (fun x:E=>inner ℝ v (londonGroundField δ x)) ∧ Continuous (londonGroundFieldGrad δ v):=by
  have hK:Continuous (londonRegK δ:E→ℝ):=(actual_london_soft_newton_continuous hδ (0:E)).1
  constructor
  · unfold londonGroundField;fun_prop
  · unfold londonGroundFieldGrad;fun_prop

def londonGroundRegularPotential (δ:ℝ)(x:E):ℝ:=
  (londonRegK δ x)^2*‖x‖^2-3*londonRegK δ x+(londonRegK δ x)^3*‖x‖^2

theorem actual_london_ground_field_trace_norm (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E){δ:ℝ}(hδ:0<δ)(x:E):
    ‖londonGroundField δ x‖^2-(∑i:I,inner ℝ (b i) (londonGroundFieldGrad δ (b i) x))=
     londonGroundRegularPotential δ x:=by
  let K:=londonRegK δ x
  have hI:Fintype.card I=3:=by rw [←Module.finrank_eq_card_basis b.toBasis,hDim]
  have hSumX:(∑i:I,(inner ℝ (b i) x)^2)=‖x‖^2:=by simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right x
  have hTrace: (∑i:I,inner ℝ (b i) (londonGroundFieldGrad δ (b i) x))=3*K-K^3*‖x‖^2:=by
    have hEq(i:I):inner ℝ (b i) (londonGroundFieldGrad δ (b i) x)=K-K^3*(inner ℝ (b i) x)^2:=by
      unfold londonGroundFieldGrad K
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      ring
    simp_rw [hEq,Finset.sum_sub_distrib,←Finset.mul_sum,hSumX,Finset.sum_const,Finset.card_univ,hI,nsmul_eq_mul]
    ring
  have hNorm:‖londonGroundField δ x‖^2=K^2*‖x‖^2:=by
    unfold londonGroundField K
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [hTrace,hNorm]
  unfold londonGroundRegularPotential K
  ring
/-- Exact global smooth square factorization of the Coulomb operator
with regularized ground orbital logarithmic derivative. No singular IBP
or spectral gap theorem is used; they are subsequent limit steps. -/
theorem actual_london_ground_regularized_square
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E){δ:ℝ}(hδ:0<δ)
    (f:E→ℝ)(V:E→E)(hf:Continuous f)(hV:Continuous V)
    (hDeriv:∀x,HasFDerivAt f (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0):
    (∫x:E,‖V x+f x•londonGroundField δ x‖^2 ∂μ)=
    (∫x:E,‖V x‖^2+(londonGroundRegularPotential δ x)*(f x)^2 ∂μ):=by
  let A:E→E:=londonGroundField δ
  let G:=fun i:I=>londonGroundFieldGrad δ (b i)
  let Trace:=fun x:E=>∑i:I,inner ℝ (b i) (G i x)
  let U:=fun x:E=>(f x)^2
  let D:=fun x:E=>(2*f x) • V x
  have hU:Continuous U:=hf.pow 2
  have hD:Continuous D:=by unfold D;fun_prop
  have hUD:∀x,HasFDerivAt U (innerSL ℝ (D x)) x:=by
    intro x
    convert (hDeriv x).pow 2 using 1
    ext z
    simp [D]
  have hUS:∀x,R≤‖x‖→U x=0:=fun x h=>by simp [U,hSupp x h]
  have H:=fun i:I=>actual_london_compact_arbitrary_coordinate_ibp μ (b i)
      (fun x=>inner ℝ (b i) (A x)) (G i) (london_ground_field_cont hδ (b i)).1 (london_ground_field_cont hδ (b i)).2
      (london_ground_field_derivative hδ (b i)) U D hU hD hUD hR hUS
  let a:=fun i:I=>fun x:E=>inner ℝ (b i) (A x)*inner ℝ (b i) (D x)
  let c:=fun i:I=>fun x:E=>U x*inner ℝ (b i) (G i x)
  have ha:∀i,Integrable (a i) μ:=fun i=>(H i).1
  have hc:∀i,Integrable (c i) μ:=fun i=>(H i).2.1
  have hRead:∀x:E,(∑i:I,a i x)=2*f x*inner ℝ (V x) (A x):=by
    intro x
    unfold a
    rw [show (∑i:I,inner ℝ (b i) (A x)*inner ℝ (b i) (D x))=inner ℝ (A x) (D x) by simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (A x) (D x)]
    unfold D
    rw [real_inner_smul_right]
    rw [show inner ℝ (A x) (V x)=inner ℝ (V x) (A x) from real_inner_comm _ _]
  have hReadC:∀x:E,(∑i:I,c i x)=U x*Trace x:=by intro x;unfold c Trace;rw [Finset.mul_sum]
  have hAi:Integrable (fun x=>2*f x*inner ℝ (V x) (A x)) μ:=by
    have h:Integrable (fun x=>∑i:I,a i x) μ:=integrable_finset_sum _ (fun i _=>ha i)
    simpa only [hRead] using h
  have hCi:Integrable (fun x=>U x*Trace x) μ:=by
    have h:Integrable (fun x=>∑i:I,c i x) μ:=integrable_finset_sum _ (fun i _=>hc i)
    simpa only [hReadC] using h
  have hIBP:(∫x:E,2*f x*inner ℝ (V x) (A x) ∂μ)= -(∫x:E,U x*Trace x ∂μ):=by
    simp_rw [←hRead,←hReadC]
    rw [integral_finset_sum _ (fun i _=>ha i),integral_finset_sum _ (fun i _=>hc i)]
    have hI:∀i:I,(∫x:E,a i x ∂μ)= -(∫x:E,c i x ∂μ):=fun i=>(H i).2.2
    simp_rw [hI,Finset.sum_neg_distrib]
  obtain ⟨hVS,_,_,_,_⟩:=actual_london_compact_test_gradient μ f V hV hDeriv hR hSupp
  have hAc:Continuous A:=by
    unfold A londonGroundField
    have hK:Continuous (londonRegK δ:E→ℝ):=(actual_london_soft_newton_continuous hδ (0:E)).1
    exact hK.smul continuous_id
  have hV2:Integrable (fun x:E=>‖V x‖^2) μ:=actual_london_compact_scalar_integrable μ _ (hV.norm.pow 2) (fun x hx=>by rw [hVS x hx,norm_zero,zero_pow (by norm_num:2≠0)])
  have hFA:Integrable (fun x:E=>‖A x‖^2*U x) μ:=actual_london_compact_scalar_integrable μ _ ((hAc.norm.pow 2).mul hU)
    (fun x hx=>by rw [hUS x hx,mul_zero])
  have hMod:∀x:E,‖V x+f x•A x‖^2=‖V x‖^2+‖A x‖^2*U x+2*f x*inner ℝ (V x) (A x):=by
    intro x
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
    unfold U;ring
  have hPot:∀x:E,londonGroundRegularPotential δ x=‖A x‖^2-Trace x:=by
    intro x
    exact (actual_london_ground_field_trace_norm hDim b hδ x).symm
  change (∫x:E,‖V x+f x•A x‖^2 ∂μ)=(∫x:E,‖V x‖^2+londonGroundRegularPotential δ x*(f x)^2 ∂μ)
  simp_rw [hMod,hPot]
  have hVFA:Integrable (fun x:E=>‖V x‖^2+‖A x‖^2*U x) μ:=hV2.add hFA
  rw [integral_add hVFA hAi,integral_add hV2 hFA,hIBP]
  have hP:Integrable (fun x:E=>(‖A x‖^2-Trace x)*(f x)^2) μ:=by
    convert hFA.sub hCi using 1
    ext x;unfold U;simp only [Pi.sub_apply];ring
  rw [integral_add hV2 hP]
  simp_rw [sub_mul,←show ∀x:E,U x=(f x)^2 from fun _=>rfl]
  rw [integral_sub hFA (by simpa only [mul_comm] using hCi)]
  simp_rw [mul_comm (Trace _) (U _)]
  ring



#print axioms actual_london_ground_regularized_square
end
end LondonLower
