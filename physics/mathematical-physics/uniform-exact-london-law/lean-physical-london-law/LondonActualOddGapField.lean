import LondonActualGeneralCompactIBP
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonRegK (δ:ℝ)(x:E):ℝ:=londonSoftCoulomb δ 0 x
def londonRegPlane (δ:ℝ)(e x:E):ℝ:=inner ℝ e x / (δ^2+(inner ℝ e x)^2)
def londonRegPlaneDeriv (δ:ℝ)(e x:E):ℝ:=(δ^2-(inner ℝ e x)^2)/(δ^2+(inner ℝ e x)^2)^2

def londonOddGapField (δ:ℝ)(e x:E):E:=(londonRegK δ x/2) • x-(londonRegPlane δ e x) • e

def londonOddGapFieldGrad (δ:ℝ)(e v x:E):E:=
  (londonRegK δ x/2) • v-((londonRegK δ x)^3/2*inner ℝ v x) • x-
  (londonRegPlaneDeriv δ e x*inner ℝ v e) • e

lemma london_reg_k_derivative {δ:ℝ}(hδ:0<δ)(x:E):HasFDerivAt (londonRegK δ) (innerSL ℝ (-(londonRegK δ x)^3 • x)) x:=by
  have H:=actual_london_soft_newton_derivative hδ (0:E) x
  simpa [londonRegK,londonSoftNewtonGradient] using H

lemma london_reg_plane_derivative {δ:ℝ}(hδ:0<δ)(e x:E):
    HasFDerivAt (londonRegPlane δ e) (innerSL ℝ ((londonRegPlaneDeriv δ e x) • e)) x:=by
  have hC:HasFDerivAt (fun u:E=>inner ℝ e u) (innerSL ℝ e) x:=(innerSL ℝ e).hasFDerivAt
  let t:=inner ℝ e x
  have hN:0<δ^2+t^2:=by positivity
  have hP:HasDerivAt (fun u:ℝ=>δ^2+u^2) (2*t) t:=by simpa using ((hasDerivAt_id t).pow 2).const_add (δ^2)
  have h:=((hasDerivAt_id t).div hP hN.ne').comp_hasFDerivAt x hC
  convert h using 1
  ext z
  simp [londonRegPlaneDeriv,t,real_inner_smul_left]
  -- denominator is strictly positive

  field_simp [hN.ne']
  ring_nf; simp

lemma london_odd_gap_field_derivative {δ:ℝ}(hδ:0<δ)(e v x:E):
    HasFDerivAt (fun u:E=>inner ℝ v (londonOddGapField δ e u)) (innerSL ℝ (londonOddGapFieldGrad δ e v x)) x:=by
  have hK:=london_reg_k_derivative hδ x
  have hP:=london_reg_plane_derivative hδ e x
  have hL:HasFDerivAt (fun u:E=>inner ℝ v u) (innerSL ℝ v) x:=(innerSL ℝ v).hasFDerivAt
  have H:=((hK.mul_const (1/2:ℝ)).mul hL).sub (hP.mul_const (inner ℝ v e))
  convert H using 1
  · funext u;unfold londonOddGapField;rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right];simp only [Pi.sub_apply,Pi.mul_apply];ring
  · ext z
    unfold londonOddGapFieldGrad
    simp [real_inner_smul_left]
    ring

lemma london_odd_gap_field_cont {δ:ℝ}(hδ:0<δ)(e v:E):
    Continuous (fun x:E=>inner ℝ v (londonOddGapField δ e x)) ∧ Continuous (londonOddGapFieldGrad δ e v):=by
  have hK:Continuous (londonRegK δ:E→ℝ):=(actual_london_soft_newton_continuous hδ (0:E)).1
  have hN:∀x:E,δ^2+(inner ℝ e x)^2≠0:=fun x=>by positivity
  have hc:Continuous (fun x:E=>inner ℝ e x):=(innerSL ℝ e).continuous
  have hden:Continuous (fun x:E=>δ^2+(inner ℝ e x)^2):=continuous_const.add (hc.pow 2)
  have hP:Continuous (londonRegPlane δ e):=hc.div hden hN
  have hD:Continuous (londonRegPlaneDeriv δ e):=(continuous_const.sub (hc.pow 2)).div (hden.pow 2) (fun x=>pow_ne_zero 2 (hN x))
  constructor
  · unfold londonOddGapField;fun_prop
  · unfold londonOddGapFieldGrad;fun_prop

/-- Actual regularized Coulomb p-orbital factorization potential, with
an exact positive hyperplane defect. No singular integration has yet
been assumed; this is the smooth algebra for the weak limit. -/
theorem actual_london_odd_gap_field_trace_norm (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E){δ:ℝ}(hδ:0<δ)(e x:E)(he:‖e‖=1):
    let K:=londonRegK δ x
    let t:=inner ℝ e x
    ‖londonOddGapField δ e x‖^2-(∑i:I,inner ℝ (b i) (londonOddGapFieldGrad δ e (b i) x))=
    (K^2*‖x‖^2)/4-3*K/2+(K^3*‖x‖^2)/2-K*t^2/(δ^2+t^2)+δ^2/(δ^2+t^2)^2:=by
  intro K t
  have hI:Fintype.card I=3:=by rw [←Module.finrank_eq_card_basis b.toBasis,hDim]
  have hSumX:(∑i:I,(inner ℝ (b i) x)^2)=‖x‖^2:=by simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right x
  have hSumE:(∑i:I,(inner ℝ (b i) e)^2)=1:=by simpa only [Real.norm_eq_abs,sq_abs,he,one_pow] using b.sum_sq_norm_inner_right e
  have hTrace: (∑i:I,inner ℝ (b i) (londonOddGapFieldGrad δ e (b i) x))=3*K/2-(K^3*‖x‖^2)/2-londonRegPlaneDeriv δ e x:=by
    have hEq(i:I):inner ℝ (b i) (londonOddGapFieldGrad δ e (b i) x)=K/2-K^3/2*(inner ℝ (b i) x)^2-londonRegPlaneDeriv δ e x*(inner ℝ (b i) e)^2:=by
      unfold londonOddGapFieldGrad K
      rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      ring
    simp_rw [hEq,Finset.sum_sub_distrib,←Finset.mul_sum,hSumX,hSumE,Finset.sum_const,Finset.card_univ,hI,nsmul_eq_mul]
    ring
  have hNorm:‖londonOddGapField δ e x‖^2=(K^2*‖x‖^2)/4-K*t*londonRegPlane δ e x+(londonRegPlane δ e x)^2:=by
    unfold londonOddGapField
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,he,one_pow,
      real_inner_smul_left,real_inner_smul_right]
    rw [show inner ℝ x e=inner ℝ e x from real_inner_comm _ _]
    unfold K t;ring
  rw [hTrace,hNorm]
  have ht:0<δ^2+t^2:=by positivity
  unfold londonRegPlane londonRegPlaneDeriv
  change _ = _
  change (K^2*‖x‖^2)/4-K*t*(t/(δ^2+t^2))+(t/(δ^2+t^2))^2-(3*K/2-(K^3*‖x‖^2)/2-(δ^2-t^2)/(δ^2+t^2)^2)=_
  field_simp [ht.ne']
  ring

#print axioms actual_london_odd_gap_field_trace_norm
end
end LondonLower
