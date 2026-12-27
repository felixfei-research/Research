import ChasmanActualBallMinimizer

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2000000

def plateRadialWeight (d:ℕ)(r:ℝ):ℝ:=r^(d-1)
def plateRadialPrimitive (d:ℕ)(h:ℝ→ℝ)(r:ℝ):ℝ:=
  ∫t in (0:ℝ)..r,plateRadialWeight d t*h t

lemma plate_radial_weight_prefix {d:ℕ}(hd:0<d){r:ℝ}(hr:0≤r):
    (∫t in Ioc (0:ℝ) r,plateRadialWeight d t)=r^d/(d:ℝ):=by
  rw [←intervalIntegral.integral_of_le hr]
  unfold plateRadialWeight
  rw [integral_pow,show d-1+1=d by omega,zero_pow hd.ne',sub_zero]
  have E:(↑(d-1):ℝ)+1=(d:ℝ):=by exact_mod_cast (show d-1+1=d by omega)
  rw [E]

lemma plate_radial_weight_prefix_square_test {d:ℕ}(hd:0<d)
    {r:ℝ}(hr:0≤r)(hr1:r≤1):
    let μ:=volume.restrict (Ioc (0:ℝ) 1)
    (∫t,(Real.sqrt (plateRadialWeight d t)*
      ((Ioc (0:ℝ) r).indicator (fun _=>1) t-r^d))^2 ∂μ)=
         r^d*(1-r^d)/(d:ℝ):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let a:=r^d
  let S:=Ioc (0:ℝ) r
  let w:=plateRadialWeight d
  have hS:S⊆Ioc (0:ℝ) 1:=fun t ht=>⟨ht.1,ht.2.trans hr1⟩
  have hw:Continuous w:=by unfold w plateRadialWeight;fun_prop
  have hI:Integrable w μ:=(hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hW:Integrable (S.indicator w) μ:=hI.indicator measurableSet_Ioc
  have hEq:∀ᵐ t∂μ,(Real.sqrt (w t)*(S.indicator (fun _=>1) t-a))^2=
      (1-2*a)*(S.indicator w t)+a^2*w t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hwt:0≤w t:=pow_nonneg ht.1.le _
    rw [mul_pow,Real.sq_sqrt hwt]
    by_cases h:t∈S
    · rw [indicator_of_mem h,indicator_of_mem h];ring
    · rw [indicator_of_notMem h,indicator_of_notMem h];ring
  intro μ'
  change (∫t,(Real.sqrt (w t)*(S.indicator (fun _=>1) t-a))^2 ∂μ)=_
  rw [integral_congr_ae hEq,integral_add (hW.const_mul _) (hI.const_mul _),integral_const_mul,integral_const_mul]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hS]
  change (1-2*a)*(∫t in S,w t)+a^2*(∫t in Ioc (0:ℝ) 1,w t)=_
  rw [plate_radial_weight_prefix hd hr,plate_radial_weight_prefix hd zero_le_one]
  unfold a
  simp only [one_pow]
  have hdR:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
  field_simp [hdR] <;> ring

/-- A sharp-enough, direct dual variance bound on the radial primitive:
centering the prefix indicator under the weight improves the naive
prefix bound by the exact factor (1−r^d), uniformly in r. -/
theorem plate_radial_primitive_bound {d:ℕ}(hd:0<d)
    (h:ℝ→ℝ)(hc:Continuous h)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0)
    {r:ℝ}(hr:0≤r)(hr1:r≤1):
    (plateRadialPrimitive d h r)^2≤
      (∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*(h t)^2)*
        (r^d*(1-r^d)/(d:ℝ)):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let S:=Ioc (0:ℝ) r
  let a:=r^d
  let w:=plateRadialWeight d
  let f:=fun t=>Real.sqrt (w t)*h t
  let g:=fun t=>Real.sqrt (w t)*(S.indicator (fun _=>1) t-a)
  have hS:S⊆Ioc (0:ℝ) 1:=fun t ht=>⟨ht.1,ht.2.trans hr1⟩
  have hw:Continuous w:=by unfold w plateRadialWeight;fun_prop
  have hs:Continuous (fun t=>Real.sqrt (w t)):=Real.continuous_sqrt.comp hw
  have hfc:Continuous f:=hs.mul hc
  have hf:MemLp f 2 μ:=by
    apply (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).2
    exact ((hfc.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsL:MemLp (fun t=>Real.sqrt (w t)) 2 μ:=by
    apply (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).2
    exact ((hs.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg:MemLp g 2 μ:=by
    have hg':MemLp (fun t=>S.indicator (fun t=>Real.sqrt (w t)) t-a*Real.sqrt (w t)) 2 μ:=
      (hsL.indicator measurableSet_Ioc).sub (hsL.const_mul a)
    convert hg' using 1
    funext t
    by_cases ht:t∈S
    · simp [g,indicator_of_mem ht];ring
    · simp [g,indicator_of_notMem ht];ring
  have hfcEq:∀ᵐt∂μ,(f t)^2=w t*(h t)^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold f w plateRadialWeight
    rw [mul_pow,Real.sq_sqrt (pow_nonneg ht.1.le _)]
  have hfgEq:∀ᵐt∂μ,f t*g t=S.indicator (fun t=>w t*h t) t-a*(w t*h t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hwt:0≤w t:=pow_nonneg ht.1.le _
    unfold f g
    by_cases htS:t∈S
    · rw [indicator_of_mem htS,indicator_of_mem htS]
      calc
        _=(Real.sqrt (w t))^2*(h t)*(1-a):=by ring
        _=_:=by rw [Real.sq_sqrt hwt];ring
    · rw [indicator_of_notMem htS,indicator_of_notMem htS]
      calc
        _=(Real.sqrt (w t))^2*(h t)*(0-a):=by ring
        _=_:=by rw [Real.sq_sqrt hwt];ring
  have hI:Integrable (fun t=>w t*h t) μ:=((hw.mul hc).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hPair:(∫t,f t*g t ∂μ)=plateRadialPrimitive d h r:=by
    rw [integral_congr_ae hfgEq]
    change (∫t,S.indicator (fun t=>w t*h t) t-a*(w t*h t) ∂μ)=_
    have hSI:Integrable (S.indicator (fun t=>w t*h t)) μ:=hI.indicator measurableSet_Ioc
    rw [integral_sub hSI (hI.const_mul a),integral_const_mul,
      integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hS]
    change (∫t in Ioc (0:ℝ) r,w t*h t)-a*(∫t in Ioc (0:ℝ) 1,w t*h t)=_
    rw [hMean,mul_zero,sub_zero,←intervalIntegral.integral_of_le hr]
    rfl
  have H:=actual_plate_integral_square_CS μ f g hf hg
  rw [hPair,integral_congr_ae hfcEq,plate_radial_weight_prefix_square_test hd hr hr1] at H
  exact H

#print axioms plate_radial_primitive_bound
end
end ChasmanFreePlate
