import RobinThinGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

noncomputable def wall (D κ ε x : ℝ) : ℝ :=
  Real.exp (κ/(Real.sqrt ε)*max 0 (D/4-|x|))

noncomputable def wallSlope (D κ ε x : ℝ) : ℝ :=
  if |x|<D/4 then (if x<0 then 1 else -1)*(κ/(Real.sqrt ε))*wall D κ ε x else 0

noncomputable def oddCut (D x : ℝ) : ℝ :=
  max (-1) (min 1 (8*x/D))

noncomputable def oddCutSlope (D x : ℝ) : ℝ :=
  if |x|<D/8 then 8/D else 0

theorem oddCut_odd (D x : ℝ) : oddCut D (-x) = -oddCut D x := by
  unfold oddCut
  rw [show (8:ℝ)*(-x)/D= -(8*x/D) by ring]
  generalize 8*x/D = y
  by_cases hL : y≤ -1
  · have hA : min (1:ℝ) (-y)=1 := min_eq_left (by linarith)
    have hB : min (1:ℝ) y=y := min_eq_right (by linarith)
    rw [hA,hB,max_eq_right (show (-1:ℝ)≤1 by norm_num),max_eq_left hL]
    norm_num
  · by_cases hR : 1≤y
    · have hA : min (1:ℝ) (-y)=-y := min_eq_right (by linarith)
      have hB : min (1:ℝ) y=1 := min_eq_left hR
      rw [hA,hB,max_eq_right (show (-1:ℝ)≤1 by norm_num),max_eq_left (show -y≤ -1 by linarith)]
    · have hA : min (1:ℝ) (-y)=-y := min_eq_right (by linarith)
      have hB : min (1:ℝ) y=y := min_eq_right (le_of_not_ge hR)
      rw [hA,hB,max_eq_right (show (-1:ℝ)≤ -y by linarith),max_eq_right (le_of_not_ge hL)]

theorem oddCut_abs_le (D x : ℝ) : |oddCut D x|≤1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem oddCut_sq_one_outside {D x : ℝ} (hD : 0<D) (hx : D/8≤|x|) :
    (oddCut D x)^2=1 := by
  unfold oddCut
  by_cases h : x<0
  · rw [abs_of_neg h] at hx
    have hh : 8*x/D≤ -1 := (div_le_iff₀ hD).mpr (by linarith)
    rw [min_eq_right (hh.trans (by norm_num)),max_eq_left hh]
    norm_num
  · rw [abs_of_nonneg (le_of_not_gt h)] at hx
    have hh : 1≤8*x/D := (le_div_iff₀ hD).mpr (by linarith)
    rw [min_eq_left hh,max_eq_right (by norm_num)]
    norm_num

theorem wall_outside {D κ ε x : ℝ} (hx : D/4≤|x|) : wall D κ ε x=1 ∧ wallSlope D κ ε x=0 := by
  simp [wall,wallSlope,max_eq_left (sub_nonpos.mpr hx),not_lt.mpr hx]

theorem wall_squared_slope {D κ ε x : ℝ} (hx : |x|<D/4) :
    (wallSlope D κ ε x)^2=(κ/(Real.sqrt ε))^2*(wall D κ ε x)^2 := by
  unfold wallSlope
  rw [if_pos hx]
  split <;> ring

theorem wall_squared_lower {D κ ε x : ℝ} (hκ : 0≤κ) (hx : |x|≤D/8) :
    Real.exp (κ*D/(4*Real.sqrt ε)) ≤ (wall D κ ε x)^2 := by
  unfold wall
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left
    (show D/8≤max 0 (D/4-|x|) from (show D/8≤D/4-|x| by linarith).trans (le_max_right _ _))
    (div_nonneg hκ (Real.sqrt_nonneg ε))
  ring_nf at hh ⊢
  linarith only [hh]

end RobinThin
