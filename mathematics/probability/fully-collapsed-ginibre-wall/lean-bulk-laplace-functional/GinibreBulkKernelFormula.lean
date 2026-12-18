import GinibreBulkEvaluationSymbol

open MeasureTheory Filter Set Real Complex
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real FourierTransform
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

lemma bulkEnergyBand_exact (y₀ p : ℝ) (hy : y₀^2 < 2) :
    bulkEnergy y₀ p < 2 ↔ -(√(2-y₀^2)) < 2*π*p ∧ 2*π*p < √(2-y₀^2) := by
  have hb : 0 < √(2-y₀^2) := Real.sqrt_pos.2 (by linarith)
  have hsq : (√(2-y₀^2))^2 = 2-y₀^2 := Real.sq_sqrt (by linarith)
  rw [← abs_lt, ← abs_of_nonneg hb.le, ← sq_lt_sq, hsq]
  unfold bulkEnergy
  constructor <;> intro h <;> linarith

def bulkKernelIntegrand (a u v u' v' p : ℝ) : ℂ :=
  (2*(a-p):ℝ) * Complex.exp ((-(a-p)*(u+u'):ℝ) + ((v-v')*p:ℝ)*Complex.I)

def bulkPrintedKernel (y₀ a u v u' v' : ℝ) : ℂ :=
  Complex.exp (-(y₀*(u-u'):ℝ)*Complex.I) * (((2*π:ℝ)⁻¹:ℝ):ℂ) *
    ∫ p in Ioo (-(√(2-y₀^2))) (√(2-y₀^2)), bulkKernelIntegrand a u v u' v' p

lemma bulkKernel_integrand_comp (y₀ a u v u' v' p : ℝ) :
    (((Real.exp (-a*u)*Real.exp (-a*u') : ℝ):ℂ) *
      ((2*bulkGramDecay y₀ 2 a p:ℝ):ℂ) *
      ((star (bulkEvalSymbol y₀ u v p)) * bulkEvalSymbol y₀ u' v' p)) =
      if bulkEnergy y₀ p < 2 then
        Complex.exp (-(y₀*(u-u'):ℝ)*Complex.I) *
          bulkKernelIntegrand a u v u' v' (2*π*p)
      else 0 := by
  by_cases hb : bulkEnergy y₀ p < 2
  · unfold bulkEvalSymbol bulkGramDecay bulkKernelIntegrand bulkShiftPhase
    rw [if_pos hb,if_pos hb,if_pos hb,if_pos hb]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.star_def, map_mul, map_add, map_sub,
      Complex.conj_ofReal, Complex.conj_I, map_neg, ← Complex.exp_conj]
    push_cast
    have halg (r A B C D X Y : ℂ) (h : A+B+C+D=X+Y) :
        Complex.exp A * Complex.exp B * r * (Complex.exp C * Complex.exp D) =
          Complex.exp X * (r * Complex.exp Y) := by
      calc
        _ = Complex.exp (A+B+C+D) * r := by simp only [Complex.exp_add]; ring
        _ = _ := by rw [h,Complex.exp_add]; ring
    apply halg
    ring_nf
    simp only [Complex.I_sq, mul_neg, neg_mul, mul_one, one_mul]
    ring

  · simp [bulkEvalSymbol,hb]

theorem bulk_actual_Gram_kernel_printed (y₀ a u v u' v' : ℝ) (ha : Real.sqrt 2 ≤ a)
    (hy : y₀^2 < 2) :
    Tendsto (fun n => bulkKernelFinite n y₀ a u v u' v') atTop
      (𝓝 (bulkPrintedKernel y₀ a u v u' v')) := by
  obtain ⟨E,hE⟩ := bulk_actual_finite_evaluations_strong y₀ u v
  obtain ⟨E',hE'⟩ := bulk_actual_finite_evaluations_strong y₀ u' v'
  have he := bulk_actual_Gram_kernel_strong_evaluations y₀ a u v u' v' ha E E' hE hE'
  let B := bulkLimitInverseSymbol y₀ 2 a (by norm_num) ha
  let F := bulkFourierL2Unitary
  have h₁ := bulk_actual_finite_evaluation_symbol y₀ u v E hE
  have h₂ := bulk_actual_finite_evaluation_symbol y₀ u' v' E' hE'
  have hB := bulkLimitInverseSymbol_ae y₀ 2 a (by norm_num) ha E'
  have hval : (((Real.exp (-a*u)*Real.exp (-a*u') : ℝ):ℂ) * ⟪E,B E'⟫_ℂ) =
      bulkPrintedKernel y₀ a u v u' v' := by
    rw [← F.inner_map_map E (B E'),L2.inner_def,← integral_const_mul]
    have H : (∫ p : ℝ, ((Real.exp (-a*u)*Real.exp (-a*u') : ℝ):ℂ) * ⟪F E p,F (B E') p⟫_ℂ) =
        ∫ p : ℝ, if bulkEnergy y₀ p < 2 then Complex.exp (-(y₀*(u-u'):ℝ)*Complex.I) *
          bulkKernelIntegrand a u v u' v' (2*π*p) else 0 := by
      apply integral_congr_ae
      filter_upwards [h₁,h₂,hB] with p hx hy' hB'
      change F E p = _ at hx
      change F E' p = _ at hy'
      change F (B E') p = _ at hB'
      rw [hx,hB',hy',RCLike.inner_apply]
      have H := bulkKernel_integrand_comp y₀ a u v u' v' p
      simp only [starRingEnd_apply] at *
      convert H using 1 <;> ring
    rw [H]
    let b := √(2-y₀^2)
    let c := 2*π
    have hc : 0 < c := by unfold c; positivity
    let s := Ioo (-b) b
    have hform : (fun p : ℝ => if bulkEnergy y₀ p < 2 then
        Complex.exp (-(y₀*(u-u'):ℝ)*Complex.I) * bulkKernelIntegrand a u v u' v' (c*p) else 0) =
        fun p => Complex.exp (-(y₀*(u-u'):ℝ)*Complex.I) *
          s.indicator (bulkKernelIntegrand a u v u' v') (c*p) := by
      funext p
      by_cases hp : bulkEnergy y₀ p < 2
      · have hin : c*p ∈ s := (bulkEnergyBand_exact y₀ p hy).1 hp
        simp [hp,hin]
      · have hin : c*p ∉ s := mt (bulkEnergyBand_exact y₀ p hy).2 hp
        simp [hp,hin]
    rw [hform,integral_const_mul,Measure.integral_comp_mul_left,abs_of_nonneg (inv_nonneg.mpr hc.le),
      integral_indicator measurableSet_Ioo,Complex.real_smul]
    unfold bulkPrintedKernel b c
    push_cast
    ring
  rwa [hval] at he

#print axioms bulk_actual_Gram_kernel_printed
end
end GinibreWall
