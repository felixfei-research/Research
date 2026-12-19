import XuCenterShift
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem exponential_convolution_scale (δ d t : ℝ) (hd : d ≠ 0) (w : ℝ → ℝ) :
    (∫ s in (0:ℝ)..(d*t), Real.exp (-δ*(d*t-s))*w s) =
      d*(∫ s in (0:ℝ)..t, Real.exp (-(δ*d)*(t-s))*w (d*s)) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t)
    (f := fun s : ℝ => Real.exp (-δ*(d*t-s))*w s) hd
  rw [mul_zero] at h
  have he : (∫ s in (0:ℝ)..t, Real.exp (-(δ*d)*(t-s))*w (d*s)) =
      ∫ s in (0:ℝ)..t, Real.exp (-δ*(d*t-d*s))*w (d*s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp
    congr 2
    ring
  rw [he,h]
  simp only [smul_eq_mul]
  field_simp

theorem physicalVelocity_scale (d σ b t : ℝ) (hd : d ≠ 0) (hσ : σ ≠ 0) (w : ℝ → ℝ) :
    physicalVelocity 1 (σ*b) w (d*t) =
      σ*physicalVelocity d b (fun s => w (d*s)/σ) t := by
  unfold physicalVelocity tubeVelocityError
  rw [exponential_convolution_scale (1/2) d t hd]
  have he : -(1:ℝ)/2*(d*t) = -(d/2)*t := by ring
  have he' : -(1/2:ℝ)*(d*t) = -(d/2)*t := by ring
  have hek : ∀ s : ℝ, Real.exp (-(d/2)*(t-s))*(w (d*s)/σ) =
      σ⁻¹ * (Real.exp (-(1/2*d)*(t-s))*w (d*s)) := by
    intro s
    have e : (d/2) = 1/2*d := by ring
    rw [e]
    ring
  simp_rw [hek, intervalIntegral.integral_const_mul]
  rw [he']
  field_simp

theorem physicalPosition_scale (d σ a b t : ℝ) (hd : d ≠ 0) (hσ : σ ≠ 0) (w : ℝ → ℝ) :
    physicalPosition 1 (d*σ*a) (σ*b) w (d*t) =
      (d*σ)*physicalPosition d a b (fun s => w (d*s)/σ) t := by
  unfold physicalPosition
  rw [exponential_convolution_scale (3*1/2) d t hd]
  simp_rw [physicalVelocity_scale d σ b _ hd hσ w]
  have he : -(3*1/2:ℝ)*(d*t) = -(3*d/2)*t := by ring
  have he' (s : ℝ) :
     Real.exp (-(3*1/2*d)*(t-s)) * (σ*physicalVelocity d b (fun u => w (d*u)/σ) s) =
       σ*(Real.exp (-(3*d/2)*(t-s))*physicalVelocity d b (fun u => w (d*u)/σ) s) := by
    have e : (3*1/2*d:ℝ) = 3*d/2 := by ring
    rw [e]; ring
  simp_rw [he', intervalIntegral.integral_const_mul]
  rw [he]
  ring

end XuLargeN
