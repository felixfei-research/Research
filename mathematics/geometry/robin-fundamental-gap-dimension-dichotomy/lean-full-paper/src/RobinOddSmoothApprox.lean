import RobinSmoothPosApprox
import RobinThinWeights
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
def smoothOddCut (D δ x : ℝ) : ℝ := -1+smoothPos δ (8*x/D+1)-smoothPos δ (8*x/D-1)
theorem smooth_odd_diff {D δ : ℝ} (hδ : 0<δ) : ContDiff ℝ 1 (smoothOddCut D δ) := by
  unfold smoothOddCut
  exact (contDiff_const.add ((smooth_pos_diff hδ).comp (by fun_prop))).sub ((smooth_pos_diff hδ).comp (by fun_prop))
theorem smooth_odd_hasDeriv {D δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    HasDerivAt (smoothOddCut D δ)
      ((8/D)*(deriv (smoothPos δ) (8*x/D+1)-deriv (smoothPos δ) (8*x/D-1))) x := by
  have H : HasDerivAt (fun x : ℝ=>8*x/D) (8/D) x := by
    simpa using ((hasDerivAt_id x).const_mul 8).div_const D
  have H1 := (smooth_pos_hasDeriv hδ (8*x/D+1)).comp x (H.add_const 1)
  have H2 := (smooth_pos_hasDeriv hδ (8*x/D-1)).comp x (H.sub_const 1)
  have H' := (H1.const_add (-1)).sub H2
  rw [←(smooth_pos_hasDeriv hδ (8*x/D+1)).deriv,←(smooth_pos_hasDeriv hδ (8*x/D-1)).deriv] at H'
  convert H' using 1 <;> ring
theorem odd_cut_pos_repr (D x : ℝ) :
    oddCut D x= -1+max 0 (8*x/D+1)-max 0 (8*x/D-1) := by
  unfold oddCut
  generalize 8*x/D=q
  by_cases h1 : q≤ -1
  · rw [min_eq_right (by linarith),max_eq_left h1,max_eq_left (by linarith : q+1≤0),max_eq_left (by linarith : q-1≤0)]
    ring
  · by_cases h2 : q≤1
    · rw [min_eq_right h2,max_eq_right (by linarith),max_eq_right (by linarith : 0≤q+1),max_eq_left (by linarith : q-1≤0)]
      ring
    · rw [min_eq_left (by linarith),max_eq_right (by norm_num),max_eq_right (by linarith : 0≤q+1),max_eq_right (by linarith : 0≤q-1)]
      ring
theorem smooth_odd_bound {D δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (x : ℝ) :
    |smoothOddCut D δ x|≤2 := by
  obtain ⟨h1,h2⟩:=smooth_pos_bounds hδ (8*x/D+1)
  obtain ⟨h3,h4⟩:=smooth_pos_bounds hδ (8*x/D-1)
  have H:=abs_le.mp (oddCut_abs_le D x)
  rw [odd_cut_pos_repr] at H
  unfold smoothOddCut
  rw [abs_le]
  constructor <;> linarith
theorem smooth_odd_deriv_bound {D δ : ℝ} (hD : 0<D) (hδ : 0<δ) (x : ℝ) :
    |deriv (smoothOddCut D δ) x|≤8/D := by
  rw [(smooth_odd_hasDeriv hδ x).deriv,abs_mul,abs_of_pos (by positivity : 0<(8:ℝ)/D)]
  have H1:=smooth_pos_deriv_bounds hδ (8*x/D+1)
  have H2:=smooth_pos_deriv_bounds hδ (8*x/D-1)
  have H : |deriv (smoothPos δ) (8*x/D+1)-deriv (smoothPos δ) (8*x/D-1)|≤1 := by
    rw [abs_le]; constructor <;> linarith [H1.1,H1.2,H2.1,H2.2]
  exact mul_le_of_le_one_right (by positivity) H
theorem smooth_odd_tendsto (D x : ℝ) :
    Tendsto (fun δ=>smoothOddCut D δ x) (𝓝[>](0:ℝ)) (𝓝 (oddCut D x)) := by
  rw [odd_cut_pos_repr]
  have hd : Tendsto (fun δ : ℝ=>δ) (𝓝[>](0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ((tendsto_const_nhds (x:=(-1:ℝ))).add (smooth_pos_joint_tendsto hd tendsto_const_nhds)).sub (smooth_pos_joint_tendsto hd tendsto_const_nhds)
theorem smooth_odd_deriv_tendsto {D x : ℝ} (hD : 0<D) (hx : |x|≠D/8) :
    Tendsto (fun δ=>deriv (smoothOddCut D δ) x) (𝓝[>](0:ℝ)) (𝓝 (oddCutSlope D x)) := by
  have h1 : 8*x/D+1≠0 := by
    intro H
    have he : x= -(D/8) := by field_simp at H; linarith
    exact hx (by rw [he,abs_neg,abs_of_pos (by positivity)])
  have h2 : 8*x/D-1≠0 := by
    intro H
    have he : x=D/8 := by field_simp at H; linarith
    exact hx (by rw [he,abs_of_pos (by positivity)])
  have H1:=smooth_pos_deriv_joint_tendsto h1 (y:=fun _=>8*x/D+1) tendsto_const_nhds
  have H2:=smooth_pos_deriv_joint_tendsto h2 (y:=fun _=>8*x/D-1) tendsto_const_nhds
  have H:= (tendsto_const_nhds (x:=(8:ℝ)/D)).mul (H1.sub H2)
  have he : (8/D)*((if 0<8*x/D+1 then 1 else 0)-(if 0<8*x/D-1 then 1 else 0))=oddCutSlope D x := by
    unfold oddCutSlope
    by_cases h : |x|<D/8
    · have hL : 0<8*x/D+1 := by have H : -1<8*x/D := (lt_div_iff₀ hD).2 (by linarith [(abs_lt.mp h).1]); linarith
      have hR : ¬0<8*x/D-1 := by have hh : 8*x/D<1 := (div_lt_iff₀ hD).2 (by linarith [(abs_lt.mp h).2]); linarith
      simp [h,hL,hR]
    · have hh : D/8 < |x| :=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx)
      by_cases hp : 0≤x
      · rw [abs_of_nonneg hp] at hh
        have hR : 0<8*x/D-1 := by have H : 1<8*x/D := (lt_div_iff₀ hD).2 (by linarith); linarith
        have hL : 0<8*x/D+1 := by linarith
        simp [h,hL,hR]
      · rw [abs_of_neg (lt_of_not_ge hp)] at hh
        have hL : ¬0<8*x/D+1 := by have H : 8*x/D< -1 := (div_lt_iff₀ hD).2 (by linarith); linarith
        have hR : ¬0<8*x/D-1 := by linarith
        simp [h,hL,hR]
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ hδ
  rw [(smooth_odd_hasDeriv hδ x).deriv]
#print axioms smooth_odd_diff
#print axioms smooth_odd_hasDeriv
#print axioms odd_cut_pos_repr
#print axioms smooth_odd_bound
#print axioms smooth_odd_deriv_bound
#print axioms smooth_odd_tendsto
#print axioms smooth_odd_deriv_tendsto
end RobinFull
