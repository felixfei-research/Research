import GinibreEdgeCriticalDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real Interval InnerProductSpace ComplexConjugate
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

def edgeCriticalPhaseStar (u : ℝ) : ℂ :=
  Complex.exp ((((Real.sqrt 2)*u : ℝ):ℂ)*Complex.I)

theorem edgeCritical_translationStar_duhamel (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (g : BulkL2) :
    Real.exp (-(Real.sqrt 2)*u) *
      ‖edgeTranslationStar n u g - edgeCriticalPhaseStar u • g‖ ≤
      (Real.sqrt 2)⁻¹ * ‖edgeRaise n g-Real.sqrt 2 • g‖ := by
  let a := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  let A : BulkEnd := Complex.I • edgeRaise n
  let q : ℂ := -(a:ℂ)*Complex.I
  let T (t : ℝ) := NormedSpace.exp ℝ (t • A)
  let e (t : ℝ) : ℂ := NormedSpace.exp ℝ (t • q)
  let v := A g + q • g
  let G (t : ℝ) := e t • T t g
  have he (t : ℝ) : e t = Complex.exp ((-(t*a):ℝ)*Complex.I) := by
    unfold e q
    rw [NormedSpace.exp_eq_exp ℝ ℂ,← Complex.exp_eq_exp_ℂ]
    congr 1
    simp [Complex.real_smul,Complex.ofReal_mul, mul_assoc]
  have hT (t : ℝ) : T t = edgeTranslationStar n t := by
    unfold T A edgeTranslationStar
    rw [NormedSpace.exp_eq_exp ℝ ℂ]
    congr 1
    rw [← smul_assoc,Complex.real_smul]
  have hEnorm (t : ℝ) : ‖e t‖ = 1 := by
    rw [he,Complex.norm_exp]
    simp [Complex.mul_re]
  have hv : ‖v‖ = ‖edgeRaise n g-a • g‖ := by
    have hi : v = Complex.I • (edgeRaise n g-a • g) := by
      unfold v A q
      rw [ContinuousLinearMap.smul_apply,smul_sub]
      change _ + (-(a:ℂ)*Complex.I) • g = _ - Complex.I • ((a:ℂ) • g)
      rw [smul_smul,neg_mul,neg_smul,mul_comm (a:ℂ),sub_eq_add_neg]
    rw [hi,norm_smul,Complex.norm_I,one_mul]
  have hG (t : ℝ) : HasDerivAt G (e t • T t v) t := by
    have hE : HasDerivAt e (e t * q) t := hasDerivAt_exp_smul_const q t
    have hTT : HasDerivAt T (T t * A) t := hasDerivAt_exp_smul_const A t
    have hTg : HasDerivAt (fun t => T t g) (T t (A g)) t := by
      let ev := (ContinuousLinearMap.apply ℂ BulkL2 g).restrictScalars ℝ
      have h := ev.hasFDerivAt.comp_hasDerivAt t hTT
      change HasDerivAt (fun t => T t g) ((T t * A) g) t at h
      exact h
    have h := hE.smul hTg
    unfold G v
    rw [map_add,map_smul,smul_add,smul_smul]
    convert h using 1 <;> module
  have hC : Continuous (fun t => e t • T t v) := by
    unfold e T
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).smul
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)
  have hFTC : ∫ t in 0..u, e t • T t v = G u-G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hC.intervalIntegrable 0 u)
  have hG0 : G 0 = g := by
    unfold G e T
    simp [NormedSpace.exp_zero,ContinuousLinearMap.one_apply]
  have hφ : e u * edgeCriticalPhaseStar u = 1 := by
    rw [he]
    unfold edgeCriticalPhaseStar
    push_cast
    rw [← Complex.exp_add]
    have hz : (-((u:ℂ)*(a:ℂ)))*Complex.I + ((Real.sqrt 2:ℂ)*↑u)*Complex.I = 0 := by unfold a; ring
    rw [hz,Complex.exp_zero]
  have hdiff : ‖G u-G 0‖ = ‖edgeTranslationStar n u g-edgeCriticalPhaseStar u • g‖ := by
    rw [hG0]
    have h : G u-g = e u • (edgeTranslationStar n u g-edgeCriticalPhaseStar u • g) := by
      unfold G
      rw [hT,smul_sub,smul_smul,hφ,one_smul]
    rw [h,norm_smul,hEnorm,one_mul]
  have hBound : ‖G u-G 0‖ ≤ ∫ t in 0..u, Real.exp (a*t)*‖v‖ := by
    rw [← hFTC]
    refine (intervalIntegral.norm_integral_le_integral_norm hu).trans ?_
    apply intervalIntegral.integral_mono_on hu (hC.norm.intervalIntegrable 0 u)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable 0 u)
    intro t ht
    rw [norm_smul,hEnorm,one_mul,hT]
    simpa [a,abs_of_nonneg ht.1,mul_comm t] using edgeTranslationStar_bound n t v
  have hinter : (∫ t in 0..u, Real.exp (a*t)) = (Real.exp (a*u)-1)/a := by
    have h (t : ℝ) : HasDerivAt (fun t => Real.exp (a*t)/a) (Real.exp (a*t)) t := by
      have H := (((hasDerivAt_id t).const_mul a).exp).div_const a
      convert H using 1 <;> simp only [id_eq,mul_one,mul_div_cancel_right₀ _ ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 u),
      mul_zero,Real.exp_zero,sub_div]
  rw [hdiff,intervalIntegral.integral_mul_const,hinter,hv] at hBound
  change Real.exp (-a*u) * _ ≤ a⁻¹ * _
  refine (mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le).trans ?_
  have heq : Real.exp (-a*u)*((Real.exp (a*u)-1)/a) = a⁻¹*(1-Real.exp (-a*u)) := by
    have hm : Real.exp (-a*u) * Real.exp (a*u) = 1 := by rw [← Real.exp_add]; ring_nf; norm_num
    rw [div_eq_mul_inv,sub_mul]
    linear_combination a⁻¹*hm
  rw [← mul_assoc,heq]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (inv_pos.mpr ha).le).trans_eq (mul_one _))
    (norm_nonneg _)

#print axioms edgeCritical_translationStar_duhamel
end
end GinibreWall
