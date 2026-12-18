import WassersteinHermiteSufficiencyCoreDraft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal Interval
noncomputable section
namespace WassersteinHermite

def rankProfile (a b t : ℝ) := a*t^2+b

def mollifiedProfile (p a b : ℝ) (n : ℕ) (t : ℝ) :=
  (rankProfile a b t ^ 2 + ((n:ℝ)+1)⁻¹)^((p-2)/2) * rankProfile a b t

def mollifiedPrimitive (p a b : ℝ) (n : ℕ) (t : ℝ) :=
  ∫ u in 0..t, mollifiedProfile p a b n u

theorem mollifiedProfile_smooth (p a b : ℝ) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollifiedProfile p a b n) := by
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (rankProfile a b) := by unfold rankProfile; fun_prop
  exact (((hc.pow 2).add contDiff_const).rpow_const_of_ne (fun x => by positivity)).mul hc

theorem mollifiedPrimitive_deriv (p a b : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (mollifiedPrimitive p a b n) (mollifiedProfile p a b n t) t :=
  (mollifiedProfile_smooth p a b n).continuous.integral_hasStrictDerivAt _ _ |>.hasDerivAt

theorem mollifiedPrimitive_smooth (p a b : ℝ) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollifiedPrimitive p a b n) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t=>(mollifiedPrimitive_deriv p a b n t).differentiableAt,
    by
      have he : deriv (mollifiedPrimitive p a b n) = mollifiedProfile p a b n :=
        funext fun t => (mollifiedPrimitive_deriv p a b n t).deriv
      rw [he]
      exact mollifiedProfile_smooth p a b n⟩

def profileBound (p a b : ℝ) : ℝ := ((‖a‖+‖b‖+1)^2+1)^((p-2)/2)*(‖a‖+‖b‖+1)
def profileExponent (p : ℝ) : ℝ := 2*p-2

theorem profileBound_pos (p a b : ℝ) : 0<profileBound p a b := by unfold profileBound; positivity

set_option maxHeartbeats 1000000 in
theorem mollifiedProfile_bound (p a b : ℝ) (hp : 2≤p) (n : ℕ) (t : ℝ) :
    ‖mollifiedProfile p a b n t‖ ≤ profileBound p a b * (1+‖t‖)^(profileExponent p) := by
  let A := ‖a‖+‖b‖+1
  let r := 1+‖t‖
  let q := (p-2)/2
  have hA : 1≤A := le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hr : 1≤r := le_add_of_nonneg_right (norm_nonneg _)
  have hq : 0≤q := by dsimp [q]; linarith
  have hF : ‖rankProfile a b t‖≤A*r^2 := by
    unfold rankProfile
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow]
    have htr : ‖t‖≤r := le_add_of_nonneg_left zero_le_one
    have hr2 : 1≤r^2 := one_le_pow₀ hr
    calc
      _ ≤ ‖a‖*r^2 + ‖b‖*r^2 := add_le_add (by gcongr) (by simpa using mul_le_mul_of_nonneg_left hr2 (norm_nonneg b))
      _ ≤ A*r^2 := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have hδ : ((n:ℝ)+1)⁻¹≤1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hr4 : 1≤r^4 := one_le_pow₀ hr
  have hF2 : rankProfile a b t^2 + ((n:ℝ)+1)⁻¹ ≤ (A^2+1)*r^4 := by
    have h := pow_le_pow_left₀ (norm_nonneg (rankProfile a b t)) hF 2
    rw [Real.norm_eq_abs,sq_abs] at h
    calc
      _ ≤ (A*r^2)^2+1 := add_le_add h hδ
      _ ≤ _ := by ring_nf; linarith
  have hS : 0 ≤ rankProfile a b t^2+((n:ℝ)+1)⁻¹ := by positivity
  change ‖(rankProfile a b t^2+((n:ℝ)+1)⁻¹)^q * rankProfile a b t‖ ≤
    (A^2+1)^q*A*r^(profileExponent p)
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hS _)]
  calc
    _ ≤ (((A^2+1)*r^4)^q)*(A*r^2) := mul_le_mul (Real.rpow_le_rpow hS hF2 hq) hF
      (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        show r^4=r^(4:ℝ) from (Real.rpow_natCast r 4).symm, ← Real.rpow_mul (by positivity)]
      rw [show r^2 = r^(2:ℝ) from (Real.rpow_two r).symm]
      rw [show (A^2+1)^q*r^((4:ℝ)*q)*(A*r^(2:ℝ))=(A^2+1)^q*A*(r^((4:ℝ)*q)*r^(2:ℝ)) by ring,
        ← Real.rpow_add (by positivity)]
      congr 1
      dsimp [q,profileExponent]
      ring

theorem mollifiedPrimitive_bound (p a b : ℝ) (hp : 2≤p) (n : ℕ) (t : ℝ) :
    ‖mollifiedPrimitive p a b n t‖ ≤ profileBound p a b * (1+‖t‖)^((profileExponent p)+1) := by
  unfold mollifiedPrimitive
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=profileBound p a b*(1+‖t‖)^(profileExponent p))
    (f:=mollifiedProfile p a b n) (fun u hu => by
      have hu' : ‖u‖≤‖t‖ := by
        rcases le_total 0 t with ht|ht
        · rw [uIoc_of_le ht] at hu
          simpa [Real.norm_eq_abs,abs_of_nonneg hu.1.le,abs_of_nonneg ht] using hu.2
        · rw [uIoc_of_ge ht] at hu
          simpa [Real.norm_eq_abs,abs_of_nonpos hu.2,abs_of_nonpos ht] using neg_le_neg hu.1.le
      exact (mollifiedProfile_bound p a b hp n u).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
          (by dsimp [profileExponent]; linarith)) (profileBound_pos p a b).le))
  apply h.trans
  rw [sub_zero,←Real.norm_eq_abs, Real.rpow_add_one (by positivity)]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (mul_nonneg (profileBound_pos p a b).le (Real.rpow_nonneg (by positivity) _))

#print axioms mollifiedPrimitive_bound
end WassersteinHermite
