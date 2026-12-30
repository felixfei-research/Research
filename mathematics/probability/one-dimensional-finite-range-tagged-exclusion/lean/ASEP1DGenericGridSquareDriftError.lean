import ASEP1DRestrictedMartingaleGridEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem squareDriftYoung (x y e:ℝ) (he:0<e):
    |(x+y)^2-x^2|≤e*x^2+(1+e⁻¹)*y^2:=by
  have H:0≤(Real.sqrt e*|x|-|y|/Real.sqrt e)^2:=sq_nonneg _
  have hs:0<Real.sqrt e:=Real.sqrt_pos.2 he
  have hs2:Real.sqrt e^2=e:=Real.sq_sqrt he.le
  have H1:(Real.sqrt e*|x|-|y|/Real.sqrt e)^2=e*x^2+e⁻¹*y^2-2*|x| * |y|:=by
    calc
      _=(Real.sqrt e)^2*|x|^2+|y|^2/(Real.sqrt e)^2-2*|x| * |y|:=by field_simp;ring
      _=_:=by rw [hs2,sq_abs,sq_abs,div_eq_mul_inv];ring
  rw [H1] at H
  rw [show (x+y)^2-x^2=2*x*y+y^2 by ring]
  calc
    _≤|2*x*y|+|y^2|:=abs_add_le _ _
    _=2*|x| * |y|+y^2:=by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg (sq_nonneg y)]
    _≤_:=by linarith
theorem genericGridSquareDriftError {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (B:Set Ω) (N:ℕ) (X Y:ℕ→Ω→ℝ) (hX:∀i,MemLp (X i) 2 μ) (hY:∀i,MemLp (Y i) 2 μ)
    (C e:ℝ) (hC:0≤C) (he:0<e) (hYB:∀i,∀ᵐa∂μ,|Y i a|≤C):
    |(∫a in B,∑i∈Finset.range N,(X i a+Y i a)^2 ∂μ)-(∫a in B,∑i∈Finset.range N,(X i a)^2 ∂μ)|≤
      e*(∫a in B,∑i∈Finset.range N,(X i a)^2∂μ)+(1+e⁻¹)*(N:ℝ)*C^2:=by
  have hI:∀i,Integrable (fun a=>(X i a)^2) μ:=fun i=>(memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).mp (hX i)
  have hJ:∀i,Integrable (fun a=>(X i a+Y i a)^2) μ:=fun i=>(memLp_two_iff_integrable_sq ((hX i).add (hY i)).aestronglyMeasurable).mp ((hX i).add (hY i))
  have hA:Integrable (fun a=>∑i∈Finset.range N,(X i a)^2) μ:=integrable_finset_sum _ (fun i _=>hI i)
  have hB':Integrable (fun a=>∑i∈Finset.range N,(X i a+Y i a)^2) μ:=integrable_finset_sum _ (fun i _=>hJ i)
  rw [←integral_sub hB'.integrableOn hA.integrableOn,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hK:0≤1+e⁻¹:=by positivity
  have hDom:∀ᵐa∂μ,‖(∑i∈Finset.range N,(X i a+Y i a)^2)-(∑i∈Finset.range N,(X i a)^2)‖≤e*(∑i∈Finset.range N,(X i a)^2)+(1+e⁻¹)*(N:ℝ)*C^2:=by
    have H:∀ᵐa∂μ,∀i,|Y i a|≤C:=ae_all_iff.mpr hYB
    filter_upwards [H] with a ha
    rw [Real.norm_eq_abs,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i∈Finset.range N,(e*(X i a)^2+(1+e⁻¹)*C^2):=Finset.sum_le_sum fun i _=>(squareDriftYoung _ _ e he).trans (add_le_add_left (mul_le_mul_of_nonneg_left (sq_le_sq' ((neg_le_neg (ha i)).trans (neg_abs_le _)) ((le_abs_self _).trans (ha i))) hK) _)
      _=_:=by simp [Finset.sum_add_distrib,Finset.mul_sum,nsmul_eq_mul,mul_assoc];ring
  have hInt:Integrable (fun a=>e*(∑i∈Finset.range N,(X i a)^2)+(1+e⁻¹)*(N:ℝ)*C^2) μ:=(hA.const_mul e).add (integrable_const _)
  apply (integral_mono_ae (hB'.sub hA).norm.integrableOn hInt.integrableOn (ae_restrict_of_ae hDom)).trans
  rw [integral_add (hA.const_mul e).integrableOn (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
  have hM:(μ.restrict B).real Set.univ≤1:=by
    unfold Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    have hh:μ B≤1:=by simpa using (measure_mono (μ:=μ) (subset_univ B))
    rw [←ENNReal.toReal_one];exact (ENNReal.toReal_le_toReal (measure_ne_top μ B) ENNReal.one_ne_top).mpr hh
  have HH:0≤(1+e⁻¹)*(N:ℝ)*C^2:=by positivity
  linarith [mul_le_mul_of_nonneg_right hM HH]
#print axioms squareDriftYoung
#print axioms genericGridSquareDriftError
end
end ASEP1D
