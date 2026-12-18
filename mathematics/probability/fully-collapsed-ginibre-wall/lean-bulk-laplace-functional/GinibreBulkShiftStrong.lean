import GinibreBulkVariableProjection
import GinibreBulkLadderCoefficients

open MeasureTheory Filter Set Metric
open scoped ENNReal SchwartzMap Topology Real InnerProductSpace

namespace GinibreWall
noncomputable section

def bulkShiftPhase (y₀ p : ℝ) (σ : ℝ) : ℂ := (y₀ : ℂ) + (σ * (2*π*p) : ℝ) * Complex.I

lemma bulkShiftPhase_norm (y₀ p σ : ℝ) (hσ : σ^2 = 1) :
    ‖bulkShiftPhase y₀ p σ‖^2 = bulkEnergy y₀ p := by
  rw [← Complex.normSq_eq_norm_sq]
  unfold bulkShiftPhase bulkEnergy
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  nlinarith [congrArg (fun t : ℝ => t*(2*π*p)^2) hσ]

def bulkShiftLimitCoeff (y₀ e σ : ℝ) (p : ℝ) : ℂ :=
  if bulkEnergy y₀ p < e then bulkShiftPhase y₀ p σ / (Real.sqrt e : ℂ) else 0

lemma bulkShiftLimitCoeff_meas (y₀ e σ : ℝ) : Measurable (bulkShiftLimitCoeff y₀ e σ) := by
  unfold bulkShiftLimitCoeff bulkEnergy bulkShiftPhase
  exact (by fun_prop : Measurable (fun p : ℝ => ((y₀ : ℂ) + (σ * (2*π*p) : ℝ) * Complex.I) /
    (Real.sqrt e : ℂ))).ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const

lemma bulkShiftLimitCoeff_bound (y₀ e σ : ℝ) (he : 0 < e) (hσ : σ^2 = 1) (p : ℝ) :
    ‖bulkShiftLimitCoeff y₀ e σ p‖ ≤ 1 := by
  unfold bulkShiftLimitCoeff
  split
  next h =>
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_one (Real.sqrt_pos.2 he)]
    nlinarith [bulkShiftPhase_norm y₀ p σ hσ,Real.sq_sqrt he.le,
      norm_nonneg (bulkShiftPhase y₀ p σ), Real.sqrt_nonneg e]
  next => simp

def bulkLimitShift (y₀ e σ : ℝ) (he : 0 < e) (hσ : σ^2 = 1) : BulkL2 →L[ℂ] BulkL2 :=
  let F := bulkFourierL2Unitary
  (Real.sqrt e : ℝ) • F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul (bulkShiftLimitCoeff y₀ e σ) (bulkShiftLimitCoeff_meas y₀ e σ)
      (bulkShiftLimitCoeff_bound y₀ e σ he hσ)).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

lemma bulkLimitShift_bound (y₀ e σ : ℝ) (he : 0 < e) (hσ : σ^2 = 1) (f : BulkL2) :
    ‖bulkLimitShift y₀ e σ he hσ f‖ ≤ Real.sqrt e * ‖f‖ := by
  unfold bulkLimitShift
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.norm_map]
  gcongr
  exact (bulkLpMul_contraction _ (bulkShiftLimitCoeff_meas y₀ e σ)
    (bulkShiftLimitCoeff_bound y₀ e σ he hσ) _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _))

lemma bulkLimitShift_ae (y₀ e σ : ℝ) (he : 0 < e) (hσ : σ^2 = 1) (f : BulkL2) :
    bulkFourierL2Unitary (bulkLimitShift y₀ e σ he hσ f) =ᵐ[volume]
      fun p => if bulkEnergy y₀ p < e then bulkShiftPhase y₀ p σ * bulkFourierL2Unitary f p else 0 := by
  let F := bulkFourierL2Unitary
  have h : bulkLimitShift y₀ e σ he hσ f =
      ((Real.sqrt e : ℝ):ℂ) • F.symm (bulkLpMul (bulkShiftLimitCoeff y₀ e σ)
        (bulkShiftLimitCoeff_meas y₀ e σ) (bulkShiftLimitCoeff_bound y₀ e σ he hσ) (F f)) := by
    unfold bulkLimitShift
    simp [F,← IsScalarTower.algebraMap_smul ℂ]
  rw [h,map_smul]
  change ((Real.sqrt e : ℝ):ℂ) • F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt e : ℝ):ℂ)
      (bulkLpMul (bulkShiftLimitCoeff y₀ e σ) (bulkShiftLimitCoeff_meas y₀ e σ)
        (bulkShiftLimitCoeff_bound y₀ e σ he hσ) (F f)),
    bulkLpMulLM_ae (bulkShiftLimitCoeff y₀ e σ) (bulkShiftLimitCoeff_meas y₀ e σ)
      (bulkShiftLimitCoeff_bound y₀ e σ he hσ) (F f)] with p hp hq
  rw [hp,Pi.smul_apply,smul_eq_mul]
  change bulkLpMul _ (bulkShiftLimitCoeff_meas y₀ e σ) (bulkShiftLimitCoeff_bound y₀ e σ he hσ) (F f) p = _ at hq
  rw [hq, bulkShiftLimitCoeff]
  by_cases hx : bulkEnergy y₀ p < e
  · rw [if_pos hx,if_pos hx,← mul_assoc]
    congr 1
    have hne : (Real.sqrt e : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 he).ne'
    field_simp [hne]
  · simp [hx]

lemma bulkShiftLimit_core (y₀ e σ : ℝ) (he : 0 < e) (hσ : σ^2 = 1) (f : 𝓢(ℝ, ℂ)) :
    bulkLimitShift y₀ e σ he hσ (bulkSchwartzLp f) =
      bulkDefLimitCutoff y₀ (bulkBandThreshold e) (bulkSchwartzLp (σ • bulkD f + y₀ • f)) := by
  apply bulkFourierL2Unitary.injective
  apply Lp.ext
  have hf : bulkFourierL2Unitary (bulkSchwartzLp f) = bulkSchwartzLp (bulkSchwartzFourier f) :=
    bulkFourierL2_schwartz f
  have hg : bulkFourierL2Unitary (bulkSchwartzLp (σ • bulkD f + y₀ • f)) =
      bulkSchwartzLp (bulkSchwartzFourier (σ • bulkD f + y₀ • f)) :=
    bulkFourierL2_schwartz _
  filter_upwards [bulkLimitShift_ae y₀ e σ he hσ (bulkSchwartzLp f),
    bulkDefLimitCutoff_ae y₀ (bulkBandThreshold e) (bulkSchwartzLp (σ • bulkD f + y₀ • f)),
    SchwartzMap.coeFn_toLp (bulkSchwartzFourier f) 2 volume,
    SchwartzMap.coeFn_toLp (bulkSchwartzFourier (σ • bulkD f + y₀ • f)) 2 volume] with
    p h₁ h₂ h₃ h₄
  rw [h₁,h₂,hf,hg]
  change bulkSchwartzLp _ p = _ at h₃ h₄
  rw [h₃,h₄,bulkThresholdFn,bulkLimR]
  have hiff := bulk_inv_threshold_iff e (bulkEnergy y₀ p) he (by unfold bulkEnergy; positivity)
  by_cases hp : bulkEnergy y₀ p < e
  · rw [if_pos hp,if_pos (hiff.2 hp),one_mul]
    have heq (c : ℝ) (g : 𝓢(ℝ, ℂ)) : c • g = (c : ℂ) • g := by
      ext x
      simp [Complex.real_smul]
    rw [heq σ,heq y₀,map_add,map_smul,map_smul]
    simp only [SchwartzMap.add_apply,SchwartzMap.smul_apply,bulkSchwartzFourier_deriv,smul_eq_mul]
    unfold bulkShiftPhase
    push_cast
    ring
  · simp [hp,mt hiff.1 hp]

theorem bulk_strong_of_dense_uniform (T : ℕ → BulkL2 →L[ℂ] BulkL2) (U : BulkL2 →L[ℂ] BulkL2)
    (C : ℝ) (hC : 0 < C)
    (hT : ∀ n x, ‖T n x‖ ≤ C * ‖x‖) (hU : ∀ x, ‖U x‖ ≤ C * ‖x‖)
    (S : Set BulkL2) (hS : Dense S)
    (h : ∀ x ∈ S, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (x : BulkL2) :
    Tendsto (fun n => T n x) atTop (𝓝 (U x)) := by
  let scale := (C⁻¹ : ℝ)
  have hTT : ∀ n x, ‖(scale • T n) x‖ ≤ ‖x‖ := by
    intro n x
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hC.le)]
    have hh := mul_le_mul_of_nonneg_left (hT n x) (inv_nonneg.mpr hC.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] at hh
  have hUU : ∀ x, ‖(scale • U) x‖ ≤ ‖x‖ := by
    intro x
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hC.le)]
    have hh := mul_le_mul_of_nonneg_left (hU x) (inv_nonneg.mpr hC.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] at hh
  have hh := bulk_strong_of_dense_contractions (fun n => scale • T n) (scale • U) hTT hUU S hS
    (fun s hs => (h s hs).const_smul scale) x
  have hs := hh.const_smul C
  simpa [ContinuousLinearMap.smul_apply,scale,smul_smul,mul_inv_cancel₀ hC.ne'] using hs

lemma bulkShiftCore_input_limit (y₀ σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => bulkSchwartzLp (σ • bulkD f + y₀ • f + (bulkN n)⁻¹ • bulkWeightX f))
      atTop (𝓝 (bulkSchwartzLp (σ • bulkD f + y₀ • f))) := by
  have hh : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
    unfold bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n => (bulkN n)⁻¹ • bulkSchwartzLp (bulkWeightX f)) atTop (𝓝 (0 : BulkL2)) := by
    simpa using hh.smul (tendsto_const_nhds (x := bulkSchwartzLp (bulkWeightX f)))
  have heq (c : ℝ) (g : 𝓢(ℝ, ℂ)) : bulkSchwartzLp (c • g) = c • bulkSchwartzLp g := by
    have eq : c • g = (c:ℂ) • g := by ext x; simp [Complex.real_smul]
    rw [eq,map_smul,← IsScalarTower.algebraMap_smul ℂ]
    rfl
  simp_rw [map_add,heq]
  simpa [map_add,heq] using (tendsto_const_nhds (x := σ • bulkSchwartzLp (bulkD f) + y₀ • bulkSchwartzLp f)).add h1

lemma bulkStrongProjection_apply_moving (T : ℕ → BulkL2 →L[ℂ] BulkL2) (U : BulkL2 →L[ℂ] BulkL2)
    (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (g : ℕ → BulkL2) (x : BulkL2)
    (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto (fun n => T n (g n)) atTop (𝓝 (U x)) := by
  have hE : Tendsto (fun n => T n (g n - x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hT n (g n-x))
    simpa using (hg.sub (tendsto_const_nhds (x := x))).norm
  have hF := hE.add (h x)
  simpa [map_sub] using hF

theorem bulk_actual_shift_strong_lower (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteLower (bulkN n) (bulkN_pos n) y₀ e he f) atTop
      (𝓝 (bulkLimitShift y₀ e 1 he (by norm_num) f)) := by
  refine bulk_strong_of_dense_uniform (fun n => bulkFiniteLower (bulkN n) (bulkN_pos n) y₀ e he)
    (bulkLimitShift y₀ e 1 he (by norm_num)) (Real.sqrt e) (Real.sqrt_pos.2 he)
    (fun n => bulkFiniteLower_bound _ _ _ _ _) (bulkLimitShift_bound _ _ _ _ _)
    (range bulkSchwartzLp) bulkSchwartzLp_denseRange ?_ f
  rintro x ⟨g,rfl⟩
  rw [bulkShiftLimit_core]
  simp only [one_smul]
  let c := bulkBandThreshold e
  let cn := fun n : ℕ => bulkBandThreshold (e-2/bulkN n)
  have hc : 0 < c := by unfold c bulkBandThreshold; positivity
  have hc' : c < 1 := by unfold c bulkBandThreshold; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hh : Tendsto (fun n : ℕ => 2/bulkN n) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1:ℝ))))
    simpa [bulkN,div_eq_mul_inv] using h.const_mul (2:ℝ)
  have hcn : Tendsto cn atTop (𝓝 c) := by
    unfold cn c bulkBandThreshold
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := e)).sub hh)
    have ht' := ht.inv₀ (show 1 + (e-0) ≠ 0 by linarith)
    simpa using ht'
  have hM := bulkStrongProjection_apply_moving (fun n => bulkPN n y₀ (cn n)) (bulkDefLimitCutoff y₀ c)
    (fun n => bulkDefFiniteCutoff_contracts _ _ _ _) (bulk_actual_variable_projection_limit y₀ c hc hc' cn hcn)
    _ _ (bulkShiftCore_input_limit y₀ 1 g)
  simp only [one_smul] at hM
  apply hM.congr'
  filter_upwards [(tendsto_order.1 hh).2 e he] with n hn
  exact (bulkFiniteLower_core _ _ _ _ he (sub_pos.mpr hn) g).symm

theorem bulk_actual_shift_strong_raise (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteRaise (bulkN n) (bulkN_pos n) y₀ e he f) atTop
      (𝓝 (bulkLimitShift y₀ e (-1) he (by norm_num) f)) := by
  refine bulk_strong_of_dense_uniform (fun n => bulkFiniteRaise (bulkN n) (bulkN_pos n) y₀ e he)
    (bulkLimitShift y₀ e (-1) he (by norm_num)) (Real.sqrt e) (Real.sqrt_pos.2 he)
    (fun n => bulkFiniteRaise_bound _ _ _ _ _) (bulkLimitShift_bound _ _ _ _ _)
    (range bulkSchwartzLp) bulkSchwartzLp_denseRange ?_ f
  rintro x ⟨g,rfl⟩
  rw [bulkShiftLimit_core]
  have hM := bulkStrongProjection_apply_moving (fun n => bulkPN n y₀ (bulkBandThreshold e))
    (bulkDefLimitCutoff y₀ (bulkBandThreshold e))
    (fun n => bulkDefFiniteCutoff_contracts _ _ _ _) (bulk_actual_physical_band_projection_limit y₀ e he)
    _ _ (bulkShiftCore_input_limit y₀ (-1) g)
  apply hM.congr'
  filter_upwards [] with n
  simpa [bulkRaiseCore,bulkPN] using (bulkFiniteRaise_core _ _ y₀ e he g).symm

#print axioms bulk_actual_shift_strong_lower
#print axioms bulk_actual_shift_strong_raise

end
end GinibreWall
