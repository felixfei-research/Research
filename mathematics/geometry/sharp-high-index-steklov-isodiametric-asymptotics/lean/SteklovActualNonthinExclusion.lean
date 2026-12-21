import SteklovActualPackedCollars

/-!
A uniform obstruction to nonthin nearly extremizing bodies at the
actual nth Steklov threshold. We prove the quantitatively sufficient
strict slope 3π/4 for nonthin bodies. We do not claim the stronger
standalone Weyl coefficient π/perimeter on a convergent nonthin family.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SharpSteklov
namespace DiameterAlignedBody

theorem nonthin_collar_slope_strictly_below_sharp :
    (3:ℝ)*Real.pi/4 < Real.pi/stripAlpha := by
  have hA := stripAlpha_lt_five_fourths
  have hP := Real.pi_pos
  have hB : (3/4:ℝ)*stripAlpha<1 := by linarith only [hA]
  apply (lt_div_iff₀ stripAlpha_positive).2
  have H := mul_lt_mul_of_pos_right hB hP
  nlinarith only [H]

theorem actual_nonthin_eventual_index_cap_strict_slope {H₀ : ℝ} (hH : 0<H₀) :
    ∀ᶠ n : ℕ in atTop,∀ (K : DiameterAlignedBody) (t : ℝ),
      0<t → K.ActualTrialIndexCap t n → H₀≤K.actualMaximumWidth →
      t < (3*Real.pi/4)*(n:ℝ) := by
  let h := actualCommonCollarHalfDepth H₀
  let D := 1/(2*h*Real.pi)
  let J := (3/2)*D+2*(goodCollarCellCount:ℝ)
  have hh : 0<h := actualCommonCollarHalfDepth_positive hH
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((36/25)*D) (24*J))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro K t ht hCap hWide
  by_contra hNot
  have hBad := le_of_not_gt hNot
  have hnR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hN₁ : (36/25)*D<(n:ℝ) := (le_max_left _ _).trans_lt (hN.trans_le hnR)
  have hN₂ : 24*J<(n:ℝ) := (le_max_right _ _).trans_lt (hN.trans_le hnR)
  let C := (t/(27/25)-1/(2*h))/Real.pi
  have hC : (25/36)*(n:ℝ)-D≤C := by
    calc
      _ = (((3*Real.pi/4)*(n:ℝ))/(27/25)-1/(2*h))/Real.pi := by
        dsimp only [D]
        field_simp [Real.pi_ne_zero,hh.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (sub_le_sub_right (div_le_div_of_nonneg_right hBad (by norm_num)) _) Real.pi_pos.le
  have hC₀ : 0≤C := by linarith only [hN₁,hC]
  have hT : 0≤t/(27/25)-1/(2*h) := by
    have H := (le_div_iff₀ Real.pi_pos).mp hC₀
    rwa [zero_mul] at H
  obtain ⟨W,hWFin,hWDim,hWA,hWN,hWQ⟩ := K.actual_both_packed_collars_negative_span hH hWide ht hT
  have hW : (Module.finrank ℝ W:ℝ)≤(n:ℝ) := by
    have e := hCap W hWFin (fun v hv => by
      obtain ⟨hH1,L,hL⟩ := hWA v hv
      exact ⟨hH1,⟨L,hL.lipschitzOnWith⟩⟩) hWN hWQ
    exact_mod_cast e
  change (3/2)*C-2*(goodCollarCellCount:ℝ)≤(Module.finrank ℝ W:ℝ) at hWDim
  have hBig : (n:ℝ)<(3/2)*C-2*(goodCollarCellCount:ℝ) := by
    dsimp only [J] at hN₂
    linarith only [hN₂,hC]
  exact (not_le_of_gt hBig) (hWDim.trans hW)

theorem actual_threshold_at_or_above_nonthin_slope_forces_thin
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop,0<t n) (hCap : ∀ᶠ n in atTop,(K n).ActualTrialIndexCap (t n) n)
    (hSlope : ∀ᶠ n : ℕ in atTop,(3*Real.pi/4)*(n:ℝ)≤t n) :
    ∀ d : ℝ,0<d → ∀ᶠ n in atTop,∀ x ∈ Icc (0:ℝ) 1,(K n).width x≤d := by
  intro d hd
  filter_upwards [hSlope,actual_nonthin_eventual_index_cap_strict_slope hd,hT,hCap] with n hS hBound htn hCapn
  intro x hx
  have hWidth : ¬ d≤(K n).actualMaximumWidth := fun hW =>
    (not_lt_of_ge hS) (hBound (K n) (t n) htn hCapn hW)
  exact ((K n).width_le_actualMaximumWidth hx).trans (lt_of_not_ge hWidth).le

theorem actual_sharp_ratio_limit_forces_thin
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop,0<t n) (hCap : ∀ᶠ n in atTop,(K n).ActualTrialIndexCap (t n) n)
    (hSharp : Tendsto (fun n : ℕ => t n/(n:ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    ∀ d : ℝ,0<d → ∀ᶠ n in atTop,∀ x ∈ Icc (0:ℝ) 1,(K n).width x≤d := by
  apply actual_threshold_at_or_above_nonthin_slope_forces_thin K t hT hCap
  have hE := (tendsto_order.1 hSharp).1 _ nonthin_collar_slope_strictly_below_sharp
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hNp : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn1)
  exact ((lt_div_iff₀ hNp).mp hn).le

#print axioms actual_nonthin_eventual_index_cap_strict_slope
#print axioms actual_sharp_ratio_limit_forces_thin
end DiameterAlignedBody
end SharpSteklov
