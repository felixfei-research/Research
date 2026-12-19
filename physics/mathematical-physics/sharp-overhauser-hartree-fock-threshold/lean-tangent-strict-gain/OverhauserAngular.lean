import OverhauserDisk
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace OverhauserActual

def diskCoulomb (r d : ℝ) : ℝ :=
  (∫ z in ball (0:Disk) r, ∫ z' in ball (0:Disk) r,
    (‖z-z'‖^2+d^2)⁻¹)/(Real.pi*r^2)

def overlapFraction (r t : ℝ) : ℝ :=
  (volume : Measure Disk).real (ball 0 r ∩ ball (WithLp.toLp 2 ![t,0]) r)/(Real.pi*r^2)

lemma norm_disk_axis (t : ℝ) : ‖(WithLp.toLp 2 ![t,0] : Disk)‖=|t| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

/-- Actual disk double-integral bound. The polar-convolution formula is
the exact independent change of variables, not a Coulomb asymptotic. -/
theorem actual_disk_log_lower {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (polarConvolution : diskCoulomb r d = 2*Real.pi*
      (∫ t in (0:ℝ)..(2*r), t/(d^2+t^2)*overlapFraction r t))
    (hi : IntervalIntegrable (fun t => t/(d^2+t^2)*overlapFraction r t) volume 0 (2*r)) :
    2*Real.pi*Real.log (r/d)-2*Real.pi ≤ diskCoulomb r d := by
  have hD (t : ℝ) : 0<d^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg t)
  have hi0 : IntervalIntegrable (fun t : ℝ => t/(d^2+t^2)*(1-t/r)) volume 0 r :=
    ((continuous_id.div (by fun_prop) (fun t => (hD t).ne')).mul (by fun_prop)).intervalIntegrable _ _
  have hiL := hi.mono (by rw [uIcc_of_le hr.le,uIcc_of_le (by linarith : (0:ℝ)≤2*r)]; exact Icc_subset_Icc_right (by linarith)) le_rfl
  have hiR := hi.mono (by rw [uIcc_of_le (by linarith : r≤2*r),uIcc_of_le (by linarith : (0:ℝ)≤2*r)]; exact Icc_subset_Icc_left hr.le) le_rfl
  have hm := intervalIntegral.integral_mono_on hr.le hi0 hiL (fun x hx => by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hx.1 (hD x).le)
    have hh := disk_overlap_lower (WithLp.toLp 2 ![x,0]) hr (by rw [norm_disk_axis,abs_of_nonneg hx.1]; exact hx.2)
    rw [norm_disk_axis,abs_of_nonneg hx.1] at hh
    apply (le_div_iff₀ (show 0<Real.pi*r^2 by positivity)).mpr
    simpa [overlapFraction,mul_comm] using hh)
  have hn : 0≤∫ t in r..(2*r), t/(d^2+t^2)*overlapFraction r t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have ht' := hr.le.trans ht.1
    exact mul_nonneg (div_nonneg ht' (hD t).le)
      (div_nonneg measureReal_nonneg (by positivity))
  have hjoin := intervalIntegral.integral_add_adjacent_intervals hiL hiR
  rw [polarConvolution, ←hjoin]
  exact (transverse_log_lower hr hd).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end OverhauserActual

namespace OverhauserActual
open scoped Topology

lemma diskCoulomb_nonnegative {r d : ℝ} : 0≤diskCoulomb r d := by
  unfold diskCoulomb
  exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ =>
    inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)

lemma distinct_of_distinct_tangent_coordinate {U ε x y : ℝ} (hε : 0<ε)
    (hxy : x≠y) (s t : Bool) :
    tangentSeparation U x ε s ≠ tangentSeparation U y ε t := by
  cases s <;> cases t <;> intro h <;> simp only [tangentSeparation,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at h
  · have hh := Real.exp_injective (neg_injective h)
    apply hxy
    rwa [div_left_inj' hε.ne',neg_inj,add_left_cancel_iff] at hh
  · linarith [Real.exp_pos (-(U+x)/ε),Real.exp_pos (-(U+y)/ε)]
  · linarith [Real.exp_pos (-(U+x)/ε),Real.exp_pos (-(U+y)/ε)]
  · have hh := Real.exp_injective h
    apply hxy
    rwa [div_left_inj' hε.ne',neg_inj,add_left_cancel_iff] at hh

theorem actual_tangent_disk_normalized {U ε x y : ℝ} (hε : 0<ε) (hU : 0<U)
    (s t : Bool) (hxy : x≠y)
    (hPolar : let r := Real.exp (-U/ε)
              let d := |tangentSeparation U x ε s-tangentSeparation U y ε t|
              diskCoulomb r d=2*Real.pi*(∫ t in (0:ℝ)..2*r,t/(d^2+t^2)*overlapFraction r t))
    (hI : let r := Real.exp (-U/ε)
          let d := |tangentSeparation U x ε s-tangentSeparation U y ε t|
          IntervalIntegrable (fun t => t/(d^2+t^2)*overlapFraction r t) volume 0 (2*r)) :
    0≤diskCoulomb (Real.exp (-U/ε)) |tangentSeparation U x ε s-tangentSeparation U y ε t| ∧
      min x y-ε*(1+Real.log 2) ≤ ε/(2*Real.pi)*
         diskCoulomb (Real.exp (-U/ε)) |tangentSeparation U x ε s-tangentSeparation U y ε t| := by
  refine ⟨diskCoulomb_nonnegative,?_⟩
  let r := Real.exp (-U/ε)
  let δ := |tangentSeparation U x ε s-tangentSeparation U y ε t|
  have hδ : 0<δ := abs_pos.mpr (sub_ne_zero.mpr (distinct_of_distinct_tangent_coordinate hε hxy s t))
  have hr : 0<r := Real.exp_pos _
  have ha := actual_disk_log_lower hr hδ hPolar hI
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
  have hlog := Real.log_le_log hδ he
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp,
      neg_add,add_div,show (-min x y)/ε=-(min x y/ε) by ring] at hlog
  have hlog' : min x y/ε-Real.log 2 ≤ Real.log (r/δ) := by
    rw [Real.log_div hr.ne' hδ.ne']; dsimp [r]; rw [Real.log_exp]
    linarith only [hlog]
  have A : (0:ℝ)<2*Real.pi := by positivity
  have hs := (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog' A.le) (2*Real.pi)).trans ha
  have hprod := mul_le_mul_of_nonneg_left hs (show 0≤ε/(2*Real.pi) by positivity)
  change _ ≤ ε/(2*Real.pi)*diskCoulomb r δ
  convert hprod using 1
  field_simp [A.ne',hε.ne'] <;> ring
end OverhauserActual
