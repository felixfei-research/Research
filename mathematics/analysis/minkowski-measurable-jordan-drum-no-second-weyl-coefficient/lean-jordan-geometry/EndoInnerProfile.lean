import EndoTubeRectangle
import EndoPrintedScale
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal

def coreArea (w u : ℝ) : ℝ := max (1-2*u) 0 * max (w-2*u) 0
def pairTube (u : ℝ) : ℝ := 5/2-2*coreArea (5/4) u
def tubeProfile (v : ℝ) : ℝ := if 0<v then v*pairTube (1/Real.sqrt v) else 0

theorem corePair_matched {u : ℝ} (hu : 0≤u) :
    coreArea 1 u + coreArea (3/2) u = 2*coreArea (5/4) u := by
  unfold coreArea
  by_cases h : u≤1/2
  · rw [max_eq_left (by linarith : 0≤1-2*u),max_eq_left (by linarith : 0≤(3:ℝ)/2-2*u),
      max_eq_left (by linarith : 0≤(5:ℝ)/4-2*u)]
    ring
  · rw [max_eq_right (by linarith : 1-2*u≤0)]
    ring

theorem pairTube_continuous : Continuous pairTube := by
  unfold pairTube coreArea
  fun_prop

theorem pairTube_bounds {u : ℝ} (hu : 0≤u) :
    0≤pairTube u ∧ pairTube u≤5/2 ∧ pairTube u≤9*u := by
  unfold pairTube coreArea
  have h₁ : max (1-2*u) 0≤1 := max_le (by linarith) zero_le_one
  have h₂ : max ((5:ℝ)/4-2*u) 0≤5/4 := max_le (by linarith) (by norm_num)
  have h₃ : 0≤max (1-2*u) 0 := le_max_right _ _
  have h₄ : 0≤max ((5:ℝ)/4-2*u) 0 := le_max_right _ _
  have hU : max (1-2*u) 0 * max ((5:ℝ)/4-2*u) 0 ≤ 1*(5/4) :=
    mul_le_mul h₁ h₂ h₄ zero_le_one
  refine ⟨by linarith,by linarith [mul_nonneg h₃ h₄],?_⟩
  by_cases h : u≤1/2
  · rw [max_eq_left (by linarith : 0≤1-2*u),max_eq_left (by linarith : 0≤(5:ℝ)/4-2*u)]
    nlinarith [sq_nonneg u]
  · linarith [mul_nonneg h₃ h₄]

theorem pairTube_positive {u : ℝ} (hu : 0<u) : 0<pairTube u := by
  unfold pairTube coreArea
  by_cases h : u≤1/2
  · rw [max_eq_left (by linarith : 0≤1-2*u),max_eq_left (by linarith : 0≤(5:ℝ)/4-2*u)]
    nlinarith [mul_nonneg hu.le (show 0≤1/2-u by linarith)]
  · rw [max_eq_right (by linarith : 1-2*u≤0)]
    norm_num

theorem tubeProfile_measurable : Measurable tubeProfile := by
  unfold tubeProfile
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · exact measurable_id.mul (pairTube_continuous.measurable.comp (measurable_const.div Real.continuous_sqrt.measurable))
  · exact measurable_const

theorem tubeProfile_continuousAt {v : ℝ} (hv : 0<v) : ContinuousAt tubeProfile v := by
  have h : ContinuousAt (fun s => s*pairTube (1/Real.sqrt s)) v :=
    continuousAt_id.mul (pairTube_continuous.continuousAt.comp
      (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.2 hv).ne'))
  apply h.congr
  filter_upwards [Ioi_mem_nhds hv] with s hs
  exact (if_pos hs).symm

theorem tubeProfile_nonneg (v : ℝ) : 0≤tubeProfile v := by
  unfold tubeProfile
  split_ifs with h
  · exact mul_nonneg h.le (pairTube_bounds (by positivity)).1
  · exact le_rfl

theorem tubeProfile_linear_bound {v : ℝ} (hv : 0≤v) : tubeProfile v ≤ 9*v := by
  unfold tubeProfile
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (pairTube_bounds (by positivity)).2.1 hv).trans (by linarith)
  · positivity

theorem tubeProfile_sqrt_bound {v : ℝ} (hv : 0≤v) : tubeProfile v ≤ 9*Real.sqrt v := by
  unfold tubeProfile
  split_ifs with h
  · have H := mul_le_mul_of_nonneg_left (pairTube_bounds (show 0≤1/Real.sqrt v by positivity)).2.2 hv
    calc
      _ ≤ v*(9*(1/Real.sqrt v)) := H
      _ = _ := by
        have hV := Real.sqrt_pos.2 h
        field_simp
        rw [Real.sq_sqrt hv]
  · positivity

#print axioms corePair_matched
#print axioms tubeProfile_sqrt_bound
end EndoJordan
