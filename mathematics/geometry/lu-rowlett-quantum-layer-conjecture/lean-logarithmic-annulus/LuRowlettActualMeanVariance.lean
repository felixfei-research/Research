import LuRowlettActualIntervalDifferencePoincare
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem actualMeanSquareDifferenceBound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:α→ℝ) (hf:MemLp f 2 μ) (hμ:0<μ.real univ) (x:α):
    ‖f x-(∫ y,f y ∂μ)/(μ.real univ)‖^2≤
      (∫ y,‖f x-f y‖^2 ∂μ)/(μ.real univ) := by
  let m:=μ.real univ
  have hm:m≠0:=ne_of_gt hμ
  let g:=fun y=>f x-f y
  have hg:MemLp g 2 μ:=(memLp_const (f x)).sub hf
  have hgI:Integrable g μ:=hg.integrable (by norm_num)
  have hfI:Integrable f μ:=hf.integrable (by norm_num)
  have hG:∫ y,g y ∂μ=m*(f x-(∫ y,f y ∂μ)/m):=by
    unfold g
    rw [integral_sub (integrable_const _) hfI,integral_const,smul_eq_mul]
    change m*f x-(∫ y,f y ∂μ)=_
    field_simp [hm] <;> ring
  have hC:=cauchyIntegralProducts (m:=μ) (fun _=>1) g (memLp_const 1) hg
  simp only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one] at hC
  have hAb:|∫ y,g y ∂μ|≤Real.sqrt m*Real.sqrt (∫ y,g y^2 ∂μ):=abs_integral_le_integral_abs.trans hC
  have hSq:=pow_le_pow_left₀ (abs_nonneg _) hAb 2
  rw [sq_abs,hG,mul_pow,mul_pow,Real.sq_sqrt hμ.le,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] at hSq
  rw [Real.norm_eq_abs,sq_abs]
  apply (le_div_iff₀ hμ).mpr
  have hs: m*((f x-(∫ y,f y ∂μ)/m)^2*m)≤m*(∫ y,g y^2 ∂μ):=by nlinarith only [hSq]
  have hfin:=le_of_mul_le_mul_left hs hμ
  simpa [g,Real.norm_eq_abs,sq_abs,mul_comm] using hfin

/-- The actual mean minimizes squared distance among constants, with an exact
variance decomposition. -/
theorem actualMeanSquareMinimal {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:α→ℝ) (hf:MemLp f 2 μ) (hμ:0<μ.real univ) (c:ℝ):
    (∫ x,‖f x-(∫ y,f y ∂μ)/(μ.real univ)‖^2 ∂μ)≤∫ x,‖f x-c‖^2 ∂μ := by
  let m:=μ.real univ
  have hm:m≠0:=ne_of_gt hμ
  let k:ℝ:=(∫ y,f y ∂μ)/m
  have hfI:Integrable f μ:=hf.integrable (by norm_num)
  have hi:∫ x,(f x-k) ∂μ=0:=by
    rw [integral_sub hfI (integrable_const _),integral_const,smul_eq_mul]
    change (∫ y,f y ∂μ)-m*k=0
    unfold k;field_simp [hm] <;> ring
  have hL:Integrable (fun x=>(f x-k)^2) μ:=realL2SquareIntegrable _ (hf.sub (memLp_const _))
  have hR:Integrable (fun x=>2*(k-c)*(f x-k)) μ:=(hfI.sub (integrable_const _)).const_mul _
  simp only [Real.norm_eq_abs,sq_abs]
  change (∫ x,(f x-k)^2 ∂μ)≤∫ x,(f x-c)^2 ∂μ
  simp_rw [show ∀ x,(f x-c)^2=(f x-k)^2+2*(k-c)*(f x-k)+(k-c)^2 from fun x=>by ring]
  have ee:=integral_add (hL.add hR) (integrable_const (μ:=μ) ((k-c)^2))
  have ee2:=integral_add hL hR
  simp only [Pi.add_apply] at ee ee2
  rw [ee,ee2,integral_const_mul,hi,mul_zero,add_zero,integral_const,smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))

#print axioms actualMeanSquareDifferenceBound
#print axioms actualMeanSquareMinimal
end
end LuRowlettLogPotential
