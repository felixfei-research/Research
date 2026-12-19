import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set
open scoped ENNReal
namespace MakWindow

noncomputable def scaledUniform (n : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/n) • volume.restrict (Ioc 0 n)

theorem scaled_uniform_cost_tail (n b R : ℝ) (hn : 0<n) (hb : 0<b) (hR : 0≤R) :
    (∫ x, (Ioi R).indicator (fun x => Real.exp (-b*x)) x ∂scaledUniform n)
      ≤ Real.exp (-b*R)/(n*b) := by
  unfold scaledUniform
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0≤1/n)]
  simp only [smul_eq_mul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  by_cases h : R ≤ n
  · have hset : Ioi R ∩ Ioc (0:ℝ) n = Ioc R n := by
      ext x
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      constructor
      · exact fun hx => ⟨hx.1,hx.2.2⟩
      · exact fun hx => ⟨hx.1,hR.trans_lt hx.1,hx.2⟩
    rw [hset, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hb.ne'),
      integral_exp]
    simp only [smul_eq_mul]
    have hM : 0 ≤ Real.exp (-(b*n)) := (Real.exp_pos _).le
    field_simp
    rw [mul_comm n b]
    linarith
  · have hset : Ioi R ∩ Ioc (0:ℝ) n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (hx.1.le.trans hx.2.2)
    rw [hset, Measure.restrict_empty, integral_zero_measure, mul_zero]
    positivity

end MakWindow
