import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter Set
open scoped Topology
namespace BoseWinding

theorem choose_tilt {J A : ℝ} (hJ : 0 < J) :
    ∃ κ > (0:ℝ), 0 ≤ J * (Real.cosh κ-1) ∧ J * (Real.cosh κ-1) ≤ 1 ∧
      A * J * (Real.cosh κ-1) ≤ κ / 2 := by
  have hd : HasDerivWithinAt (fun x : ℝ => (A*J)*(Real.cosh x-1)) 0 (Ioi 0) 0 := by
    simpa using (((Real.hasDerivAt_cosh (0:ℝ)).sub_const (1:ℝ)).const_mul (A*J)).hasDerivWithinAt
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (by simp)).mp hd
  have hev := hs.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have hc : Tendsto (fun x : ℝ => J*(Real.cosh x-1)) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun x : ℝ => J*(Real.cosh x-1)) 0 := by fun_prop
    simpa using (hh.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (J*(Real.cosh 0-1))))
  have hm : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨κ,hκ,hsl,hgain⟩ := (hm.and (hev.and (hc.eventually_lt_const zero_lt_one))).exists
  refine ⟨κ,hκ,mul_nonneg hJ.le (sub_nonneg.mpr (Real.one_le_cosh κ)),hgain.le,?_⟩
  rw [slope_fun_def_field] at hsl
  simp only [Real.cosh_zero,sub_self,mul_zero,sub_zero] at hsl
  linarith [(div_lt_iff₀ hκ).mp hsl]

theorem partition_log_bound (F : ℝ → ℝ) {J A δ : ℝ} {L : ℕ}
    (hF : ConvexOn ℝ univ F) (hF1 : 0 ≤ F (J+1)) (hF2 : F (J+2) ≤ A*L)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    F (J+δ)-F J ≤ δ * (A*L) := by
  by_cases hzero : δ=0
  · simp [hzero]
  by_cases hone : δ=1
  · have h := hF.slope_mono_adjacent (x := J) (y := J+1) (z := J+2)
      (mem_univ _) (mem_univ _) (by linarith) (by linarith)
    simp only [show J+1-J=1 by ring,show J+2-(J+1)=1 by ring,div_one] at h
    simp [hone]
    linarith
  · have h0 : 0<δ := lt_of_le_of_ne hδ (Ne.symm hzero)
    have h1 : δ<1 := lt_of_le_of_ne hδ1 hone
    have h := hF.slope_mono_adjacent (x := J) (y := J+δ) (z := J+1)
      (mem_univ _) (mem_univ _) (by linarith) (by linarith)
    -- Adjacent comparison at J+1 gives a bound on the first secant.
    have hac := hF.secant_mono (a:=J) (x:=J+δ) (y:=J+1)
      (mem_univ _) (mem_univ _) (mem_univ _) (by linarith) (by linarith) (by linarith)
    have hb := hF.slope_mono_adjacent (x := J) (y := J+1) (z := J+2)
      (mem_univ _) (mem_univ _) (by linarith) (by linarith)
    simp only [show J+1-J=1 by ring,show J+2-(J+1)=1 by ring,div_one] at hb
    change (F (J+δ)-F J) / (J+δ-J) ≤ (F (J+1)-F J)/(J+1-J) at hac
    rw [show J+δ-J=δ by ring,show J+1-J=1 by ring,div_one] at hac
    exact (div_le_iff₀ h0).mp (hac.trans (by linarith)) |>.trans_eq (mul_comm _ _)

end BoseWinding
