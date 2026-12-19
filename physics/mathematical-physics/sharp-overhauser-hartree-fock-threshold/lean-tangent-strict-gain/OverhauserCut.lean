import OverhauserGreen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace OverhauserActual

def cut (U : ℝ) (n : ℕ) : ℝ→ℝ :=
  (Icc ((n+1:ℝ)⁻¹) (U-(n+1:ℝ)⁻¹)).indicator (tangentSine U)

lemma cut_meas (U : ℝ) (n : ℕ) : Measurable (cut U n) :=
  (show Measurable (tangentSine U) by unfold tangentSine; fun_prop).indicator measurableSet_Icc

lemma cut_abs (U : ℝ) (n : ℕ) (t : ℝ) : |cut U n t|≤1 := by
  by_cases ht : t∈Icc ((n+1:ℝ)⁻¹) (U-(n+1:ℝ)⁻¹)
  · rw [cut,indicator_of_mem ht,tangentSine]; exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  · simp [cut,indicator_of_notMem ht]

lemma cut_tendsto_at {U t : ℝ} (ht : t∈Ioo 0 U) :
    Tendsto (fun n : ℕ => cut U n t) atTop (𝓝 (tangentSine U t)) := by
  have hinv : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  have he := (tendsto_order.mp hinv).2 (min t (U-t)) (lt_min ht.1 (sub_pos.mpr ht.2))
  apply (tendsto_congr' _).mp tendsto_const_nhds
  filter_upwards [he] with n hn
  have hx₁ := hn.trans_le (min_le_left _ _)
  have hx₂ := hn.trans_le (min_le_right _ _)
  have hx : t ∈ Icc ((n+1:ℝ)⁻¹) (U-(n+1:ℝ)⁻¹) := ⟨hx₁.le,by linarith⟩
  exact (indicator_of_mem hx _).symm

lemma cut_tendsto_ae {U : ℝ} :
    ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) U)),
      Tendsto (fun n : ℕ => cut U n t) atTop (𝓝 (tangentSine U t)) := by
  rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=U))]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  exact cut_tendsto_at hx

theorem cut_mass_tendsto {U : ℝ} (hU : 0<U) :
    Tendsto (fun n : ℕ => normSq U (cut U n)) atTop (𝓝 (normSq U (tangentSine U))) := by
  simp only [normSq,intervalIntegral.integral_of_le hU.le]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>1)
  · exact fun n => ((cut_meas U n).pow_const _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (cut_abs U n x)
  · filter_upwards [cut_tendsto_ae (U:=U)] with x hx
    exact hx.pow 2

lemma cut_green_point {U : ℝ} (hU : 0<U) {x : ℝ} (hx : x∈Ioc 0 U) :
    Tendsto (fun n : ℕ => green U (cut U n) x) atTop (𝓝 (green U (tangentSine U) x)) := by
  simp only [green,intervalIntegral.integral_of_le hU.le]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>U)
  · intro n
    exact ((show Measurable (fun y : ℝ => min x y) by fun_prop).mul (cut_meas U n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_min hx.1.le hy.1.le)]
    exact (mul_le_mul_of_nonneg_left (cut_abs U n y) (le_min hx.1.le hy.1.le)).trans
      (by simpa using (min_le_left x y).trans hx.2)
  · filter_upwards [cut_tendsto_ae (U:=U)] with y hy
    exact tendsto_const_nhds.mul hy

end OverhauserActual

namespace OverhauserActual

lemma cut_green_meas {U : ℝ} (hU : 0<U) (n : ℕ) : Measurable (green U (cut U n)) := by
  unfold green
  simp only [intervalIntegral.integral_of_le hU.le]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hmin : Measurable (fun p : ℝ×ℝ => min p.1 p.2) := by fun_prop
  exact (hmin.mul ((cut_meas U n).comp measurable_snd)).stronglyMeasurable

lemma cut_green_abs {U : ℝ} (hU : 0<U) (n : ℕ) {x : ℝ} (hx : x∈Ioc 0 U) :
    |green U (cut U n) x|≤U*U := by
  unfold green
  simp only [intervalIntegral.integral_of_le hU.le, ← Real.norm_eq_abs]
  have hn : ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) U), ‖min x y * cut U n y‖≤U := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_min hx.1.le hy.1.le)]
    exact (mul_le_mul_of_nonneg_left (cut_abs U n y) (le_min hx.1.le hy.1.le)).trans
      (by simpa using (min_le_left x y).trans hx.2)
  have he := norm_integral_le_of_norm_le_const hn
  simpa [Measure.real,Measure.restrict_apply,Real.volume_Ioc,ENNReal.toReal_ofReal hU.le] using he

theorem cut_quadratic_tendsto {U : ℝ} (hU : 0<U) :
    Tendsto (fun n : ℕ => quadratic U (cut U n)) atTop (𝓝 (quadratic U (tangentSine U))) := by
  simp only [quadratic,intervalIntegral.integral_of_le hU.le]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>U*U)
  · intro n
    exact ((cut_meas U n).mul (cut_green_meas hU n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (cut_abs U n y) (cut_green_abs hU n hy) (abs_nonneg _) zero_le_one).trans
      (by simp)
  · filter_upwards [cut_tendsto_ae (U:=U),ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy hr
    exact hy.mul (cut_green_point hU hr)

theorem bounded_interior_trial_gain {U : ℝ} (hU : 0<U) (hp : Real.pi^3<4*U^2) :
    ∃ n : ℕ, Real.pi*normSq U (cut U n) < quadratic U (cut U n) := by
  have hh := (cut_quadratic_tendsto hU).sub ((cut_mass_tendsto hU).const_mul Real.pi)
  have hpos : 0 < quadratic U (tangentSine U)-Real.pi*normSq U (tangentSine U) :=
    sub_pos.mpr (exact_tangent_sine_gain hU hp)
  have he := (tendsto_order.mp hh).1 0 hpos
  obtain ⟨n, h⟩ := he.exists
  exact ⟨n,sub_pos.mp h⟩

end OverhauserActual
