import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace OverhauserActual

abbrev Disk := EuclideanSpace ℝ (Fin 2)

lemma midpoint_ball_in_disk_overlap (w : Disk) {r : ℝ} :
    ball ((1/2:ℝ) • w) (r-‖w‖/2) ⊆ ball (0:Disk) r ∩ ball w r := by
  intro z hz
  have h₀ : dist ((1/2:ℝ) • w) (0:Disk) = ‖w‖/2 := by
    rw [dist_zero_right, norm_smul]
    norm_num
    ring
  have h₁ : dist ((1/2:ℝ) • w) w = ‖w‖/2 := by
    rw [dist_eq_norm, show (1/2:ℝ) • w-w = (-(1/2):ℝ) • w by module, norm_smul]
    norm_num
    ring
  exact ⟨by
    change dist z 0 < r
    have h := dist_triangle z ((1/2:ℝ) • w) 0
    rw [h₀] at h
    exact h.trans_lt (by linarith [show dist z ((1/2:ℝ) • w)<r-‖w‖/2 from hz]),
    by
    change dist z w < r
    have h := dist_triangle z ((1/2:ℝ) • w) w
    rw [h₁] at h
    exact h.trans_lt (by linarith [show dist z ((1/2:ℝ) • w)<r-‖w‖/2 from hz])⟩

theorem disk_overlap_lower (w : Disk) {r : ℝ} (hr : 0<r) (hw : ‖w‖≤r) :
    Real.pi*r^2*(1-‖w‖/r) ≤ (volume : Measure Disk).real (ball 0 r ∩ ball w r) := by
  have h := measureReal_mono (μ:=volume) (midpoint_ball_in_disk_overlap w (r:=r))
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two] at h
  have hrN : 0≤r-‖w‖/2 := by linarith
  have hπ : 0≤Real.pi := Real.pi_pos.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrN, ENNReal.toReal_ofReal hπ] at h
  have heq : Real.pi*r^2*(1-‖w‖/r) + Real.pi*(‖w‖/2)^2 =
      Real.pi*(r-‖w‖/2)^2 := by field_simp; ring

  nlinarith [mul_nonneg hπ (sq_nonneg (‖w‖/2))]

end OverhauserActual

namespace OverhauserActual

lemma radial_integral_log {r d : ℝ} (hd : 0<d) :
    (∫ t in (0:ℝ)..r, t/(d^2+t^2)) = (Real.log (d^2+r^2)-Real.log (d^2))/2 := by
  have hd0 : ∀ t : ℝ, 0<d^2+t^2 := fun t => add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg t)
  have hder (t : ℝ) : HasDerivAt (fun z => Real.log (d^2+z^2)/2) (t/(d^2+t^2)) t := by
    have hh := ((hasDerivAt_id t).pow 2).const_add (d^2)
    convert ((Real.hasDerivAt_log (hd0 t).ne').comp t hh).div_const 2 using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Function.comp_apply]
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ => t/(d^2+t^2)) volume 0 r :=
    (continuous_id.div (by fun_prop) (fun t => (hd0 t).ne')).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hi]
  simp
  ring

theorem transverse_log_lower {r d : ℝ} (hr : 0<r) (hd : 0<d) :
    2*Real.pi*Real.log (r/d)-2*Real.pi ≤
      2*Real.pi*(∫ t in (0:ℝ)..r, t/(d^2+t^2)*(1-t/r)) := by
  have hp (t : ℝ) : 0<d^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg t)
  have hc : Continuous (fun t : ℝ => t/(d^2+t^2)) :=
    continuous_id.div (by fun_prop) (fun t => (hp t).ne')
  have hc₂ : Continuous (fun t : ℝ => t^2/(d^2+t^2)) :=
    (continuous_id.pow 2).div (by fun_prop) (fun t => (hp t).ne')
  have heq : (∫ t in (0:ℝ)..r,t/(d^2+t^2)*(1-t/r)) =
      (∫ t in (0:ℝ)..r,t/(d^2+t^2)) - (1/r)*(∫ t in (0:ℝ)..r,t^2/(d^2+t^2)) := by
    rw [←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (hc.intervalIntegrable _ _) ((continuous_const.mul hc₂).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hpen : (∫ t in (0:ℝ)..r,t^2/(d^2+t^2)) ≤ r := by
    have hm := intervalIntegral.integral_mono_on (μ:=volume) hr.le (hc₂.intervalIntegrable 0 r)
      (intervalIntegrable_const (c:=1)) (fun t _ => by
        apply (div_le_iff₀ (hp t)).mpr
        nlinarith only [sq_nonneg d])
    simpa using hm
  have hlog : Real.log (r/d) ≤ (∫ t in (0:ℝ)..r, t/(d^2+t^2)) := by
    rw [radial_integral_log hd,Real.log_div hr.ne' hd.ne',Real.log_pow]
    have hh : Real.log (r^2) ≤ Real.log (d^2+r^2) :=
      Real.log_le_log (sq_pos_of_pos hr) (by nlinarith only [sq_nonneg d])
    rw [Real.log_pow] at hh
    norm_num at hh ⊢
    linarith
  have hpen' : (1/r)*(∫ t in (0:ℝ)..r,t^2/(d^2+t^2)) ≤ 1 := by
    calc
      _ ≤ (1/r)*r := mul_le_mul_of_nonneg_left hpen (by positivity)
      _ = 1 := by field_simp
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub hlog hpen') (by positivity : 0≤2*Real.pi)
  linarith only [hh]

end OverhauserActual

namespace OverhauserActual

def tangentSeparation (U x ε : ℝ) (s : Bool) : ℝ :=
  (if s then 1 else -1)*Real.exp (-(U+x)/ε)

theorem tangent_disk_kernel_bound {U ε x y : ℝ} (hε : 0<ε) (hU : 0<U)
    (s t : Bool)
    (hδ : tangentSeparation U x ε s ≠ tangentSeparation U y ε t) :
    2*Real.pi*(min x y/ε-Real.log 2)-2*Real.pi ≤
      2*Real.pi*(∫ z in (0:ℝ)..Real.exp (-U/ε),
        z/(|tangentSeparation U x ε s-tangentSeparation U y ε t|^2+z^2)*
          (1-z/Real.exp (-U/ε))) := by
  let r := Real.exp (-U/ε)
  let δ := |tangentSeparation U x ε s-tangentSeparation U y ε t|
  have hδp : 0<δ := abs_pos.mpr (sub_ne_zero.mpr hδ)
  have hR : 0<r := Real.exp_pos _
  have hav (x : ℝ) (s : Bool) : |tangentSeparation U x ε s|=Real.exp (-(U+x)/ε) := by
    cases s <;> simp [tangentSeparation,abs_of_pos (Real.exp_pos _)]
  have hl (z : ℝ) (hz : min x y≤z) :
      Real.exp (-(U+z)/ε) ≤ Real.exp (-(U+min x y)/ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le)
  have he : δ ≤ 2*Real.exp (-(U+min x y)/ε) := by
    calc
      _≤|tangentSeparation U x ε s|+|tangentSeparation U y ε t| := abs_sub _ _
      _≤_ := by
        rw [hav,hav,two_mul]
        exact add_le_add (hl x (min_le_left _ _)) (hl y (min_le_right _ _))
  have hlog := Real.log_le_log hδp he
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hlog
  have hh := transverse_log_lower (r:=r) (d:=δ) hR hδp
  change _ ≤ _
  apply le_trans _ hh
  rw [Real.log_div hR.ne' hδp.ne']
  dsimp [r]
  rw [Real.log_exp]
  have lin : min x y/ε-Real.log 2 ≤ -U/ε-Real.log δ := by
    rw [neg_add,add_div,show (-min x y)/ε = -(min x y/ε) by ring] at hlog
    linarith
  have hm := mul_le_mul_of_nonneg_left lin (by positivity : 0≤2*Real.pi)
  linarith only [hm]

end OverhauserActual
