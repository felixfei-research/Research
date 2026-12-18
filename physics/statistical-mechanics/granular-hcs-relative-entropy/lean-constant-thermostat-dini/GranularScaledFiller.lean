import GranularConstantDini
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def hotScale (lam R : ℝ) : ℝ := Real.exp (-lam*R)*R^2

noncomputable def exactFiller (lam R : ℝ) (b : Vel→ℝ) : Vel→ℝ :=
  (Real.exp (-2*lam*R)*R^3) • dilate R b

theorem exactFiller_apply (lam R : ℝ) (hR : 0<R) (b : Vel→ℝ) (v : Vel) :
    exactFiller lam R b v=Real.exp (-2*lam*R)*b (R⁻¹ • v) := by
  unfold exactFiller dilate
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hR.ne']

theorem exactFiller_floor (lam R : ℝ) (hR : 0<R) (b : Vel→ℝ)
    (hb : ∀ v,‖v‖≤2 → b v=1) (v : Vel) (hv : ‖v‖≤2*R) :
    Real.exp (-2*lam*R)≤exactFiller lam R b v := by
  rw [exactFiller_apply lam R hR, hb, mul_one]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  exact (inv_mul_le_iff₀ hR).mpr (by simpa [mul_comm] using hv)

theorem power_exp_lam_atTop {lam : ℝ} (h : 0<lam) (n : ℕ) :
    Tendsto (fun R : ℝ => R^n*Real.exp (-lam*R)) atTop (𝓝 0) := by
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop h)
  have HH := H.div_const (lam^n)
  simp only [Function.comp_def,mul_pow,zero_div] at HH
  apply HH.congr'
  filter_upwards with R
  simp only [id_eq]
  rw [show lam^n * R^n * Real.exp (-(lam*R)) = (R^n*Real.exp (-lam*R))*lam^n by ring]
  exact mul_div_cancel_right₀ _ (pow_pos h n).ne'

theorem hotScale_tends_zero {lam : ℝ} (hlam : 0<lam) :
    Tendsto (hotScale lam) atTop (𝓝 0) := by
  exact (power_exp_lam_atTop hlam 2).congr' (Filter.Eventually.of_forall (fun R => mul_comm _ _))

theorem exactFiller_weight_ratio (lam : ℝ) (hlam : 0<lam) (b : Vel→ℝ)
    (hb : ThirdMomentProfile b) (hn : ∀ v,0≤b v) :
    Tendsto (fun R => weightedNorm volume (exactFiller lam R b)/hotScale lam R) atTop (𝓝 0) := by
  have L := ((power_exp_lam_atTop hlam 1).const_mul (moment 0 b)).add
    ((power_exp_lam_atTop hlam 3).const_mul (moment 2 b))
  have L' : Tendsto (fun R => moment 0 b*(R*Real.exp (-lam*R))+
      moment 2 b*(R^3*Real.exp (-lam*R))) atTop (𝓝 0) := by simpa using L
  apply L'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  unfold exactFiller hotScale
  rw [weighted_smul,abs_of_nonneg (by positivity),weighted_dilate _ hb hn _ hR]
  rw [show -2*lam*R= -lam*R + (-lam*R) by ring,Real.exp_add]
  field_simp [hR.ne',Real.exp_ne_zero] <;> ring

theorem hot_core_weight {lam R : ℝ} (hR : 1≤R) {p : Vel→ℝ} (hp : ThirdMomentProfile p)
    (hp0 : ∀ v,0≤p v) (hS : ∀ v,p v≠0 → ‖v‖≤R+1)
    (hm : (∫ v,p v)=Real.exp (-lam*R)) :
    weightedNorm volume p≤5*hotScale lam R := by
  unfold weightedNorm
  calc
    _ ≤ ∫ v, (5*R^2)*p v := by
      apply integral_mono hp.second ((density_integrable hp).const_mul _)
      intro v
      change |p v| * weight2 v≤(5*R^2)*p v
      rw [abs_of_nonneg (hp0 v)]
      by_cases h : p v=0
      · simp [h]
      · rw [mul_comm (p v)]
        apply mul_le_mul_of_nonneg_right _ (hp0 v)
        unfold weight2
        have H := pow_le_pow_left₀ (norm_nonneg v) (hS v h) 2
        nlinarith only [H,mul_nonneg (show 0≤R-1 by linarith) (show 0≤4*R+2 by linarith)]
    _ = _ := by rw [integral_const_mul,hm,hotScale]; ring

end GranularLocal
