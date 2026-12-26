import KleinGordonLaplaceMomentDerivative

open scoped ENNReal NNReal Convolution
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
local instance : (volume : Measure ℝ).IsNegInvariant := ⟨by
  change Measure.map (fun x : ℝ=>-x) volume=volume
  simpa using Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩
set_option maxHeartbeats 1300000

noncomputable def exponentialRayWeight (s : ℂ) (f : ℝ→Wiener) (t : ℝ) : Wiener :=
  Complex.exp (-s*(t:ℂ)) • f t

theorem exponentialRayWeight_causal (s : ℂ) (f : ℝ→Wiener) (hf : Causal f) :
    Causal (exponentialRayWeight s f) := fun t ht=>by simp [exponentialRayWeight,hf t ht]

theorem exponentialRayWeight_conv (s : ℂ) (f g : ℝ→Wiener) :
    exponentialRayWeight s (rayConv f g)=rayConv (exponentialRayWeight s f) (exponentialRayWeight s g) := by
  funext t
  unfold exponentialRayWeight rayConv
  change Complex.exp (-s*(t:ℂ)) • (∫ u : ℝ,wienerConvolution (f u) (g (t-u))) =
    ∫ u : ℝ,wienerConvolution (Complex.exp (-s*(u:ℂ)) • f u) (Complex.exp (-s*((t-u:ℝ):ℂ)) • g (t-u))
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exponentialRayWeight_fold (s : ℂ) (f : ℝ→Wiener) (j : ℕ) :
    exponentialRayWeight s (rayFold f j)=rayFold (exponentialRayWeight s f) j := by
  induction j with
  | zero => funext t;simp [rayFold,exponentialRayWeight]
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change exponentialRayWeight s (rayConv f (rayFold f (j+1))) =
        rayConv (exponentialRayWeight s f) (rayFold (exponentialRayWeight s f) (j+1))
      rw [exponentialRayWeight_conv,ih]

noncomputable def wienerPowerPositive (v : Wiener) (j : ℕ) : Wiener :=
  match j with
  | 0=>0
  | 1=>v
  | j+2=>wienerConvolution v (wienerPowerPositive v (j+1))

theorem integral_rayFold_power (f : ℝ→Wiener) (hf : BoundedIntegrable f) (j : ℕ) :
    (∫ t,rayFold f j t)=wienerPowerPositive (∫ t,f t) j := by
  induction j with
  | zero => simp [rayFold,wienerPowerPositive]
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (∫ t,rayConv f (rayFold f (j+1)) t)=
        wienerConvolution (∫ t,f t) (wienerPowerPositive (∫ t,f t) (j+1))
      rw [←ih]
      exact MeasureTheory.integral_convolution wienerConvolutionCLM hf.1 (rayFold_boundedIntegrable f hf _).1

theorem rayConv_integral_norm_le (f g : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) :
    (∫ t,‖rayConv f g t‖) ≤ (∫ t,‖f t‖)*(∫ t,‖g t‖) := by
  let L : ℝ→L[ℝ] ℝ→L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let h : ℝ→ℝ := (fun t=>‖f t‖) ⋆[L] (fun t=>‖g t‖)
  have hhi : Integrable h := hf.1.norm.integrable_convolution L hg.1.norm
  have hfi := (rayConv_boundedIntegrable hf hg).1.norm
  have hh : ∀ t,‖rayConv f g t‖≤h t := by
    intro t
    unfold h
    rw [rayConv_apply]
    apply (norm_integral_le_integral_norm _).trans
    have h1 := (boundedIntegrable_convolution_exists wienerConvolutionCLM hf hg t).norm
    have h2 := boundedIntegrable_convolution_exists L (boundedIntegrable_norm hf) (boundedIntegrable_norm hg) t
    change (∫ u,‖wienerConvolution (f u) (g (t-u))‖) ≤ ∫ u,‖f u‖*‖g (t-u)‖
    exact integral_mono h1 h2 (fun u=>wienerConvolution_norm_le _ _)
  have he := MeasureTheory.integral_convolution L hf.1.norm hg.1.norm
  have hle := integral_mono hfi hhi hh
  exact hle.trans_eq he

theorem rayFold_integral_norm_le (f : ℝ→Wiener) (hf : BoundedIntegrable f) (j : ℕ) :
    (∫ t,‖rayFold f j t‖) ≤ (∫ t,‖f t‖)^j := by
  induction j with
  | zero => simp [rayFold]
  | succ j ih =>
    cases j with
    | zero => simp [rayFold]
    | succ j =>
      change (∫ t,‖rayConv f (rayFold f (j+1)) t‖)≤ (∫ t,‖f t‖)^(j+1+1)
      refine (rayConv_integral_norm_le f _ hf (rayFold_boundedIntegrable f hf _)).trans ?_
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_right ih (integral_nonneg (fun _=>norm_nonneg _))

end KGActual
#print axioms KGActual.exponentialRayWeight_fold
#print axioms KGActual.integral_rayFold_power
#print axioms KGActual.rayFold_integral_norm_le
