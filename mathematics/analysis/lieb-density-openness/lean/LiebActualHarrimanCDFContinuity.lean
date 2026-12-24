import LiebActualConcreteLatticeFiller

/-! Actual uniform continuity of the Harriman cumulative coordinate
at positive mass. The L¹ difference of squared marginal roots follows
from their genuine strong L² convergence by Cauchy–Schwarz. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

theorem actual_Harriman_marginal_mass_toLp (a : ℝ→ℝ) (ha : MemLp a 2) :
    (∫ t,(a t)^2)=‖ha.toLp a‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with t ht
  rw [ht]
  simp [pow_two]

theorem actual_Harriman_marginal_mass_continuity
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ t,(a n t)^2) atTop (𝓝 (∫ t,(a0 t)^2)) := by
  have hT := actual_toLp_strong_from_squared_integral volume a a0 ha ha0
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  simp_rw [actual_Harriman_marginal_mass_toLp _ (ha _)]
  rw [actual_Harriman_marginal_mass_toLp a0 ha0]
  exact hT.norm.pow 2

theorem actual_Harriman_square_difference_L1
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0)) :
    (∀ n,Integrable (fun t=>|(a n t)^2-(a0 t)^2|)) ∧
    Tendsto (fun n=>∫ t,|(a n t)^2-(a0 t)^2|) atTop (𝓝 0) := by
  have hT := actual_toLp_strong_from_squared_integral volume a a0 ha ha0
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  have hSumMem (n) : MemLp (fun t=>a n t+a0 t) 2 := (ha n).add ha0
  have hSubMem (n) : MemLp (fun t=>a n t-a0 t) 2 := (ha n).sub ha0
  have hI (n) : Integrable (fun t=>|(a n t)^2-(a0 t)^2|) := by
    have h := ((hSubMem n).integrable_mul (hSumMem n)).abs
    convert h using 1
    funext t
    change |(a n t)^2-(a0 t)^2|=|(a n t-a0 t)*(a n t+a0 t)|
    congr 1
    ring
  refine ⟨hI,?_⟩
  have hSumLp (n) : (hSumMem n).toLp (fun t=>a n t+a0 t)=(ha n).toLp (a n)+ha0.toLp a0 := by
    apply Lp.ext
    filter_upwards [(hSumMem n).coeFn_toLp,(ha n).coeFn_toLp,ha0.coeFn_toLp,
      Lp.coeFn_add ((ha n).toLp (a n)) (ha0.toLp a0)] with t h1 h2 h3 h4
    change ((ha n).toLp (a n)+ha0.toLp a0) t=((ha n).toLp (a n)) t+(ha0.toLp a0) t at h4
    rw [h1,h4,h2,h3]
  have hSumT : Tendsto (fun n=>Real.sqrt (∫ t,(a n t+a0 t)^2)) atTop
      (𝓝 ‖ha0.toLp a0+ha0.toLp a0‖) := by
    have h := (hT.add (tendsto_const_nhds (x:=ha0.toLp a0))).norm
    have he (n) : Real.sqrt (∫ t,(a n t+a0 t)^2)=‖(ha n).toLp (a n)+ha0.toLp a0‖ := by
      rw [actual_Harriman_marginal_mass_toLp _ (hSumMem n),hSumLp,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he]
    exact h
  have hSubT : Tendsto (fun n=>Real.sqrt (∫ t,(a n t-a0 t)^2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hS
    simpa only [Function.comp_apply,Real.sqrt_zero] using h
  have hCS (n) : (∫ t,|(a n t)^2-(a0 t)^2|)≤
      Real.sqrt (∫ t,(a n t-a0 t)^2)*Real.sqrt (∫ t,(a n t+a0 t)^2) := by
    have hA : MemLp (fun t=>|a n t-a0 t|) (ENNReal.ofReal 2) := by
      simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using (hSubMem n).norm
    have hB : MemLp (fun t=>|a n t+a0 t|) (ENNReal.ofReal 2) := by
      simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using (hSumMem n).norm
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _=>abs_nonneg _) (Filter.Eventually.of_forall fun _=>abs_nonneg _) hA hB
    simp only [Real.rpow_two,←Real.sqrt_eq_rpow,sq_abs] at h
    have he : (fun t=>|(a n t)^2-(a0 t)^2|)=(fun t=>|a n t-a0 t| * |a n t+a0 t|) := by
      funext t
      rw [←abs_mul]
      congr 1
      ring
    rw [he]
    exact h
  have hU := hSubT.mul hSumT
  simp only [zero_mul] at hU
  exact squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) hCS hU

theorem actual_Harriman_CDF_uniform_error
    (a b : ℝ→ℝ) (m n : ℝ) (hm : 0<m) (hn : 0<n)
    (ha : Integrable (fun t=>(a t)^2)) (hb : Integrable (fun t=>(b t)^2))
    (hBMass : (∫ t,(b t)^2)=n) (hDiff : Integrable (fun t=>|(a t)^2-(b t)^2|))
    (t : ℝ) :
    |harrimanCDF a m t-harrimanCDF b n t|≤
      (∫ u,|(a u)^2-(b u)^2|)/m+n * |m⁻¹-n⁻¹| := by
  let A := ∫ u in Iic t,(a u)^2
  let B := ∫ u in Iic t,(b u)^2
  have hD : |A-B|≤∫ u,|(a u)^2-(b u)^2| := by
    have he : A-B=∫ u in Iic t,(a u)^2-(b u)^2 := by
      exact (integral_sub ha.restrict hb.restrict).symm
    rw [he]
    have h1 := norm_integral_le_integral_norm (f:=fun u=>(a u)^2-(b u)^2) (μ:=volume.restrict (Iic t))
    rw [Real.norm_eq_abs] at h1
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (setIntegral_le_integral hDiff (Filter.Eventually.of_forall fun _=>abs_nonneg _))
  have hB0 : 0≤B := integral_nonneg fun u=>sq_nonneg _
  have hB1 : B≤n := by
    rw [←hBMass]
    exact setIntegral_le_integral hb (Filter.Eventually.of_forall fun _=>sq_nonneg _)
  change |A/m-B/n|≤_
  have he : A/m-B/n=(A-B)/m+B*(m⁻¹-n⁻¹) := by ring
  rw [he]
  calc
    _ ≤ |(A-B)/m|+|B*(m⁻¹-n⁻¹)| := abs_add_le _ _
    _ = |A-B|/m+B * |m⁻¹-n⁻¹| := by rw [abs_div,abs_of_nonneg hm.le,abs_mul,abs_of_nonneg hB0]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hD hm.le)
      (mul_le_mul_of_nonneg_right hB1 (abs_nonneg _))

theorem actual_Harriman_CDF_uniform_continuity
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (m : ℕ→ℝ) (m0 : ℝ) (hm : ∀ n,0<m n) (hm0 : 0<m0)
    (hMass : ∀ n,(∫ t,(a n t)^2)=m n) (hMass0 : (∫ t,(a0 t)^2)=m0) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t,|harrimanCDF (a n) (m n) t-harrimanCDF a0 m0 t|<ε := by
  have hmT := actual_Harriman_marginal_mass_continuity a a0 ha ha0 hS
  simp_rw [hMass,hMass0] at hmT
  obtain ⟨hI,hL1⟩ := actual_Harriman_square_difference_L1 a a0 ha ha0 hS
  have hInvT := hmT.inv₀ hm0.ne'
  have hAbs : Tendsto (fun n=>|(m n)⁻¹-m0⁻¹|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hInvT.sub (tendsto_const_nhds (x:=m0⁻¹))).abs
  have hUp : Tendsto (fun n=>(∫ u,|(a n u)^2-(a0 u)^2|)/(m n)+m0 * |(m n)⁻¹-m0⁻¹|) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero,add_zero] using (hL1.div hmT hm0.ne').add
      ((tendsto_const_nhds (x:=m0)).mul hAbs)
  intro ε hε
  filter_upwards [hUp.eventually (Iio_mem_nhds hε)] with n hn t
  exact (actual_Harriman_CDF_uniform_error (a n) a0 (m n) m0 (hm n) hm0
    ((memLp_two_iff_integrable_sq (ha n).aestronglyMeasurable).mp (ha n))
    ((memLp_two_iff_integrable_sq ha0.aestronglyMeasurable).mp ha0) hMass0 (hI n) t).trans_lt hn

#print axioms actual_Harriman_marginal_mass_toLp
#print axioms actual_Harriman_marginal_mass_continuity
#print axioms actual_Harriman_square_difference_L1
#print axioms actual_Harriman_CDF_uniform_error
#print axioms actual_Harriman_CDF_uniform_continuity
end
end LiebFiniteSpinSewing
