import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology
namespace QMC
noncomputable section

lemma normal_ray_nonzero {q : ℝ → ℝ} {q' : ℝ} (h0 : q 0=0) (hne : q'≠0)
    (hd : HasDerivAt q q' 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, q s≠0 := by
  have hs : Tendsto (fun t : ℝ => (q t - q 0)/t) (𝓝[>] 0) (𝓝 q') := by
    simpa [div_eq_inv_mul,smul_eq_mul,zero_add] using hd.tendsto_slope_zero_right
  filter_upwards [hs.eventually (IsOpen.mem_nhds isOpen_ne (show q'∈{x : ℝ| x≠0} from hne))] with t ht
  intro hz
  apply ht
  simp [hz,h0]

lemma heat_profiles_imbalance {p₁ p₂ L U a : ℝ}
    (hp₁ : 0<p₁) (hp₂ : 0<p₂) (hL : 0<L) (hU : 0<U) (ha : 0<a)
    {κ₁ κ₂ M : ℝ → ℝ}
    (hK : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<M s ∧ L*M s≤κ₂ s ∧
      κ₁ s≤U*M s*Real.exp (-a/(s^2))) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0<p₁*κ₂ s-p₂*κ₁ s := by
  have hr : Tendsto (fun s : ℝ => -a/(s^2)) (𝓝[>] 0) atBot := by
    have hu : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s:=Ioi (0:ℝ))
      · have hh : ContinuousAt (fun s : ℝ => s^2) 0 := (continuous_id.pow 2).continuousAt
        simpa using hh.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sq_pos_of_pos (show 0<t from ht)
    have hinv := tendsto_inv_nhdsGT_zero.comp hu
    have hpos : 0<a := ha
    have h := (tendsto_const_nhds (x:=a)).pos_mul_atTop hpos hinv
    have hn := tendsto_neg_atTop_atBot.comp h
    simpa [Function.comp_def, div_eq_mul_inv, neg_mul] using hn
  have ht := Real.tendsto_exp_atBot.comp hr
  have hc : 0<p₁*L/(p₂*U) := div_pos (mul_pos hp₁ hL) (mul_pos hp₂ hU)
  filter_upwards [hK, ht.eventually (gt_mem_nhds hc)] with s hk hl
  have hcross : p₂*U*Real.exp (-a/(s^2))<p₁*L := by
    rw [mul_comm]
    exact (lt_div_iff₀ (mul_pos hp₂ hU)).mp hl
  have hcross' := mul_lt_mul_of_pos_right hcross hk.1
  have h₁ := mul_le_mul_of_nonneg_left hk.2.2 hp₂.le
  have h₂ := mul_le_mul_of_nonneg_left hk.2.1 hp₁.le
  nlinarith only [hcross',h₁,h₂]

lemma heat_integral_strict {c : ℝ → ℝ} {a b : ℝ} (hab : 0<a ∧ a<b)
    (hnonneg : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0≤c t) (hint : Integrable c (volume.restrict (Ioi 0)))
    (hpositive : ∀ t∈Ioo a b, 0<c t) : 0<∫ t in Ioi 0,c t := by
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := fun _ hx => hab.1.trans hx.1
  have hp : 0<(volume.restrict (Ioi (0:ℝ))) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hsub,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab.2)
  exact hp.trans_le (measure_mono fun t ht => ne_of_gt (hpositive t ht))
end
end QMC
