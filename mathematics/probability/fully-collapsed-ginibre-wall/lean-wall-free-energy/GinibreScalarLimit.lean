import GinibreFullGram
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Filter Set
open scoped Topology

namespace GinibreWall

noncomputable def diskRate (a t θ : ℝ) : ℝ := 2*(a-(diskSymbol t θ).im)

theorem diskRate_lower (a t θ : ℝ) (ha : Real.sqrt 2 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1-t ≤ diskRate a t θ := by
  have hs : Real.sqrt t ≤ (1+t)/2 := by
    nlinarith [sq_nonneg (Real.sqrt t-1),Real.sq_sqrt ht]
  have h2 : 1 ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
    simpa using this
  have hy : (diskSymbol t θ).im ≤ Real.sqrt 2*((1+t)/2) := by
    rw [diskSymbol_im,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ Real.sqrt 2*Real.sqrt t*1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
  unfold diskRate
  have h := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1-t by linarith)
  linarith

theorem trueDiskRealGram_tendsto (a t θ : ℝ) (ha : Real.sqrt 2 ≤ a) (ht : 0 ≤ t) (ht1 : t < 1) :
    Tendsto (fun L : ℝ => trueDiskRealGram a L t θ) atTop (𝓝 (trueDiskInfiniteScalar a t θ)) := by
  let r := diskRate a t θ
  have hr : 0 < r := (sub_pos.mpr ht1).trans_le (diskRate_lower a t θ ha ht ht1.le)
  have hneg : -r < 0 := neg_neg_of_pos hr
  have hfi := integrableOn_exp_mul_Ioi hneg (0:ℝ)
  have h := intervalIntegral_tendsto_integral_Ioi (a := (0:ℝ)) hfi tendsto_id
  rw [integral_exp_mul_Ioi hneg, mul_zero,Real.exp_zero,neg_div_neg_eq,one_div] at h
  simpa only [trueDiskRealGram,trueDiskInfiniteScalar,r,diskRate,neg_mul] using h

theorem finiteScalar_le_infinite (a L t θ : ℝ) (ha : Real.sqrt 2 ≤ a)
    (ht : 0 ≤ t) (ht1 : t < 1) (hL : 0 ≤ L) :
    trueDiskRealGram a L t θ ≤ trueDiskInfiniteScalar a t θ := by
  let r := diskRate a t θ
  have hr : 0 < r := (sub_pos.mpr ht1).trans_le (diskRate_lower a t θ ha ht ht1.le)
  have hneg : -r < 0 := neg_neg_of_pos hr
  have hfi := integrableOn_exp_mul_Ioi hneg (0:ℝ)
  have hInt : trueDiskRealGram a L t θ = ∫ u in (0:ℝ)..L, Real.exp (-r*u) := by
    simp [trueDiskRealGram,r,diskRate,neg_mul]
  rw [hInt,intervalIntegral.integral_of_le hL]
  change _ ≤ r⁻¹
  -- Compare the interval against the complete half-line.
  have hEq : (∫ u in Ioi (0:ℝ), Real.exp (-r*u)) = r⁻¹ := by
    rw [integral_exp_mul_Ioi hneg,mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
  rw [← hEq]
  exact setIntegral_mono_set hfi (Eventually.of_forall (fun u => Real.exp_nonneg _))
    Ioc_subset_Ioi_self.eventuallyLE

theorem trueDiskFiniteLog_bound (a L t θ : ℝ) (ha : Real.sqrt 2 ≤ a)
    (ht : 0 ≤ t) (ht1 : t < 1) (hL : 1 ≤ L) :
    ‖(Real.log (trueDiskRealGram a L t θ):ℂ)‖ ≤
      |Real.log (lowerGramConstant a)| - Real.log (1-t) := by
  have ha0 := (Real.sqrt_nonneg 2).trans ha
  have hl := (trueDiskRealGram_range a L t θ ha0 hL ht ht1.le).1
  have hpos : 0 < trueDiskRealGram a L t θ := (Real.exp_pos _).trans_le hl
  have hInf : trueDiskRealGram a L t θ ≤ (1-t)⁻¹ :=
    (finiteScalar_le_infinite a L t θ ha ht ht1 (zero_le_one.trans hL)).trans
      (inv_anti₀ (sub_pos.mpr ht1) (diskRate_lower a t θ ha ht ht1.le))
  have hlow := Real.log_le_log (Real.exp_pos _) hl
  change Real.log (lowerGramConstant a) ≤ Real.log (trueDiskRealGram a L t θ) at hlow
  have hhi := Real.log_le_log hpos hInf
  rw [Real.log_inv] at hhi
  have ht0 : Real.log (1-t) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr ht1.le) (by linarith)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hA : -|Real.log (lowerGramConstant a)| ≤ Real.log (lowerGramConstant a) :=
    (abs_le.mp (show |Real.log (lowerGramConstant a)| ≤ _ from le_rfl)).1
  constructor <;> linarith [abs_nonneg (Real.log (lowerGramConstant a))]


set_option maxHeartbeats 450000 in
theorem diskLog_limit_infinite (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    Tendsto (fun L : ℝ => diskMean (fun t θ => (Real.log (trueDiskRealGram a L t θ):ℂ)))
      atTop (𝓝 (diskMean (fun t θ => (Real.log (trueDiskInfiniteScalar a t θ):ℂ)))) := by
  let f := fun L t θ => (Real.log (trueDiskRealGram a L t θ):ℂ)
  let g := fun t θ => (Real.log (trueDiskInfiniteScalar a t θ):ℂ)
  let C := fun t => |Real.log (lowerGramConstant a)| - Real.log (1-t)
  let A : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹
  have hπ : 0 < 2*Real.pi := by positivity
  have ha0 := (Real.sqrt_nonneg 2).trans ha
  have hcont (L : ℝ) (hL : 1 ≤ L) : Continuous (Function.uncurry (fun t θ =>
      (Real.log (max (lowerGramConstant a) (trueDiskRealGram a L t θ)):ℂ))) := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.log (continuous_const.max (continuous_trueDiskRealGram a L))
    intro x
    exact ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _))
  have hEq (L t θ : ℝ) (hL : 1 ≤ L) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      f L t θ = (Real.log (max (lowerGramConstant a) (trueDiskRealGram a L t θ)):ℂ) := by
    dsimp [f]
    rw [max_eq_right (trueDiskRealGram_range a L t θ ha0 hL ht ht1).1]
  have htθ (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
      Tendsto (fun L : ℝ => ∫ θ in (0:ℝ)..2*Real.pi, f L t θ) atTop
          (𝓝 (∫ θ in (0:ℝ)..2*Real.pi, g t θ)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C t)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      apply Continuous.aestronglyMeasurable
      have hc := (hcont L hL).comp ((continuous_const : Continuous (fun _ : ℝ => t)).prodMk continuous_id)
      change Continuous (fun θ : ℝ =>
        (Real.log (max (lowerGramConstant a) (trueDiskRealGram a L t θ)):ℂ)) at hc
      simpa only [← hEq L t _ hL ht ht1.le] using hc
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      filter_upwards with θ _
      exact trueDiskFiniteLog_bound a L t θ ha ht ht1 hL
    · exact intervalIntegrable_const
    · filter_upwards with θ _
      have hp : 0 < trueDiskInfiniteScalar a t θ :=
        inv_pos.mpr ((sub_pos.mpr ht1).trans_le (diskRate_lower a t θ ha ht ht1.le))
      exact ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log hp.ne').tendsto.comp (trueDiskRealGram_tendsto a t θ ha ht ht1)))
  let F := fun L t => A * (∫ θ in (0:ℝ)..2*Real.pi, f L t θ)
  let G := fun t => A * (∫ θ in (0:ℝ)..2*Real.pi, g t θ)
  change Tendsto (fun L => ∫ t in (0:ℝ)..1, F L t) atTop (𝓝 (∫ t in (0:ℝ)..1, G t))
  have ht_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence C
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    let F₀ := fun t => A * ∫ θ in (0:ℝ)..2*Real.pi,
      (Real.log (max (lowerGramConstant a) (trueDiskRealGram a L t θ)):ℂ)
    have hc : Continuous F₀ := continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont L hL) _ _)
    refine hc.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    change F₀ t = F L t
    simp only [F,F₀,← hEq L t _ hL ht.1.le ht.2]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    filter_upwards [ht_ne] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    change ‖F L t‖ ≤ C t
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 2*Real.pi)
      (C := C t) (f := f L t) (fun θ _ => trueDiskFiniteLog_bound a L t θ ha hmem.1.le
        (lt_of_le_of_ne hmem.2 ht) hL)
    unfold F A
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hπ]
    refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hπ.le)).trans_eq ?_
    rw [sub_zero,abs_of_pos hπ]
    field_simp
  · unfold C
    have hlog : IntervalIntegrable Real.log volume (0:ℝ) 1 := intervalIntegral.intervalIntegrable_log'
    have hc : IntervalIntegrable (fun t : ℝ => Real.log (1-t)) volume 0 1 := by
      simpa only [sub_self,sub_zero] using (hlog.comp_sub_left 1).symm
    exact IntervalIntegrable.sub intervalIntegrable_const hc
  · filter_upwards [ht_ne] with t ht ht'
    rw [uIoc_of_le zero_le_one] at ht'
    exact (htθ t ht'.1.le (lt_of_le_of_ne ht'.2 ht)).const_mul A

#print axioms diskLog_limit_infinite
end GinibreWall
