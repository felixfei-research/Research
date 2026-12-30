import ASEP1DLineDynkinArrowTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem integral_square_mass_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:α→ℝ) (hf:MemLp f 2 μ):
    (∫x,f x∂μ)^2≤μ.real Set.univ*(∫x,(f x)^2∂μ):=by
  let a:=μ.real Set.univ
  let b:=∫x,f x∂μ
  let c:=∫x,f x^2∂μ
  have ha:0≤a:=ENNReal.toReal_nonneg
  have hfI:Integrable f μ:=hf.integrable (by norm_num)
  have hff:Integrable (fun x=>f x^2) μ:=by simpa only [pow_two] using hf.integrable_mul hf
  have H:0≤∫x,(a*f x-b)^2∂μ:=integral_nonneg fun _=>sq_nonneg _
  have E:∀x,(a*f x-b)^2=((fun x=>a^2*f x^2)-(fun x=>2*a*b*f x)) x+b^2:=by intro x;simp only [Pi.sub_apply];ring
  simp_rw [E] at H
  rw [integral_add ((hff.const_mul _).sub (hfI.const_mul _)) (integrable_const _)] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hff.const_mul _) (hfI.const_mul _),integral_const_mul,integral_const_mul,integral_const] at H
  change 0≤a^2*c-2*a*b*b+a*b^2 at H
  change b^2≤a*c
  by_cases he:a=0
  · have hm:μ Set.univ=0:=by
      by_contra h0
      have :=ENNReal.toReal_pos h0 (measure_ne_top μ Set.univ)
      exact (ne_of_gt this) he
    have hμ:μ=0:=Measure.measure_univ_eq_zero.mp hm
    simp [b,c,hμ]
  · have ha':0<a:=lt_of_le_of_ne ha (Ne.symm he)
    have h0:0≤a*(a*c-b^2):=by nlinarith only [H]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 ha')
#print axioms integral_square_mass_bound
end
end ASEP1D
