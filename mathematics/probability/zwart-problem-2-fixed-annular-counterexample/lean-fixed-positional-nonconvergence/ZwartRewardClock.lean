import ZwartRewardFormula
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

open Set Filter MeasureTheory
open scoped Topology
namespace ZwartFixed
noncomputable section

/-- The Poisson excursion block SLLNs are used separately for clock and
rewards; the occupation ratio is then derived through clock inversion. -/
theorem clock_ratio_from_block_slln
    (clock reward : ℕ→ℝ) (total : ℝ→ℝ) (index : ℝ→ℕ)
    (d w B : ℝ) (hd : 0<d) (hB : 0≤B)
    (hclock : Tendsto (fun n : ℕ=>clock n/(n:ℝ)) atTop (𝓝 d))
    (hreward : Tendsto (fun n : ℕ=>reward n/(n:ℝ)) atTop (𝓝 w))
    (hMono : Monotone clock)
    (hClock : ∀ T≥0, clock (index T)≤T ∧ T<clock (index T+1))
    (hLast : ∀ T≥0, |total T-reward (index T)|≤B*(clock (index T+1)-clock (index T))) :
    Tendsto (fun T=>total T/T) atTop (𝓝 (w/d)) := by
  have hi : Tendsto index atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (max (clock (n+1)) 0)] with T hT
    by_contra! hc
    have hT0 : 0≤T := (le_max_right _ _).trans hT
    have hh := (hClock T hT0).2
    exact (not_lt_of_ge ((hMono (by omega : index T+1≤n+1)).trans ((le_max_left _ _).trans hT))) hh
  have hn : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop _
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv := tendsto_inv_atTop_zero.comp hcast
  have hPlus : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have he : (fun n : ℕ => ((n+1:ℕ):ℝ)/(n:ℝ)) =ᶠ[atTop] (fun n : ℕ => 1+(n:ℝ)⁻¹) := by
      filter_upwards [hn] with n hn'
      push_cast
      rw [add_div, div_self (by exact_mod_cast Nat.ne_of_gt hn'), one_div]
    simpa using ((tendsto_const_nhds.add hInv).congr' (he.symm))
  have hNext : Tendsto (fun n : ℕ=>clock (n+1)/(n:ℝ)) atTop (𝓝 d) := by
    have ht := (hclock.comp (tendsto_add_atTop_nat 1)).mul hPlus
    have he : (fun n : ℕ=>clock (n+1)/((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)/(n:ℝ))) =
        (fun n : ℕ=>clock (n+1)/(n:ℝ)) := by
      funext n
      have hN : ((n+1:ℕ):ℝ)≠0 := by positivity
      field_simp
    rw [show d*1=d by ring] at ht
    exact ht.congr (congrFun he)
  have hT0 : ∀ᶠ T : ℝ in atTop, 0<T := eventually_gt_atTop _
  have hI0 : ∀ᶠ T : ℝ in atTop, 0<(index T : ℝ) := by
    filter_upwards [hi hn] with x hx
    exact_mod_cast hx
  have hA : Tendsto (fun T=>T/(index T:ℝ)) atTop (𝓝 d) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hclock.comp hi) (hNext.comp hi)
    · filter_upwards [hT0,hI0] with T ht hI
      exact div_le_div_of_nonneg_right (hClock T ht.le).1 hI.le
    · filter_upwards [hT0,hI0] with T ht hI
      exact div_le_div_of_nonneg_right (hClock T ht.le).2.le hI.le
  have hErr : Tendsto (fun T => (total T-reward (index T))/(index T:ℝ)) atTop (𝓝 0) := by
    have hRange : Tendsto (fun T=>B*(clock (index T+1)/(index T:ℝ)-clock (index T)/(index T:ℝ)))
        atTop (𝓝 0) := by
      simpa using (hNext.comp hi |>.sub (hclock.comp hi)).const_mul B
    apply squeeze_zero_norm' ?_ hRange
    filter_upwards [hT0,hI0] with T ht hiT
    rw [norm_div,Real.norm_of_nonneg hiT.le,Real.norm_eq_abs,← sub_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hLast T ht.le) hiT.le
  have hw : Tendsto (fun T => total T/(index T:ℝ)) atTop (𝓝 w) := by
    have hu := hErr.add (hreward.comp hi)
    simp only [zero_add] at hu
    refine hu.congr (fun T=> ?_)
    change (total T-reward (index T))/(index T:ℝ)+reward (index T)/(index T:ℝ)= _
    rw [←add_div,sub_add_cancel]
  have hFinal := hw.div hA hd.ne'
  refine hFinal.congr' ?_
  filter_upwards [hI0,hT0] with T hI hT
  change (total T/(index T:ℝ))/(T/(index T:ℝ))=_
  field_simp
end
end ZwartFixed
