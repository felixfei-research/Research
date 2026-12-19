import XuFreshTape
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem tubeVelocity_lin (δ t k : ℝ) :
    tubeVelocityError δ (fun s => k*s) t =
      ∫ s in (0:ℝ)..t, Real.exp (-(δ/2)*(t-s))*k := by
  let G := fun s => Real.exp (-(δ/2)*(t-s))*(k*s)
  have hg (s : ℝ) : HasDerivAt G
      (Real.exp (-(δ/2)*(t-s))*k + (δ/2)*(Real.exp (-(δ/2)*(t-s))*(k*s))) s := by
    have hd : HasDerivAt (fun s : ℝ => -(δ/2)*(t-s)) (δ/2) s := by
      convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(δ/2)) using 1
      dsimp; ring
    convert hd.exp.mul ((hasDerivAt_id s).const_mul k) using 1
    dsimp; ring
  have h1 : Continuous (fun s : ℝ => Real.exp (-(δ/2)*(t-s))*k) := by fun_prop
  have h2 : Continuous (fun s : ℝ => (δ/2)*(Real.exp (-(δ/2)*(t-s))*(k*s))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
    ((h1.add h2).intervalIntegrable 0 t)
  dsimp [G] at h
  rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero,
    mul_zero,mul_zero,sub_zero] at h
  unfold tubeVelocityError
  linarith

theorem center_velocity_shift (δ c t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalVelocity δ (3*δ*c/2) (fun s => w s+(3*δ^2*c/4)*s) t =
      3*δ*c/2 + physicalVelocity δ 0 w t := by
  let k := 3*δ^2*c/4
  let v := 3*δ*c/2
  have hconst : physicalVelocity δ v (fun s => k*s) t = v := by
    have h := scalar_variation (δ/2) t (fun _ => k) (fun _ => v)
      continuous_const continuous_const (fun s => by
        have h : k - δ/2*v = 0 := by dsimp [k,v]; ring
        simpa [h] using (hasDerivAt_const s v))
    unfold physicalVelocity
    rw [tubeVelocity_lin]
    exact h.symm
  have hc : Continuous (fun s : ℝ => w s+k*s) := by fun_prop
  have hl := tubeVelocity_sub δ t hc
    (show Continuous (fun s : ℝ => k*s) by fun_prop)
  have hs : (fun s : ℝ => (w s + k*s)-k*s) = w := by funext s; ring
  rw [hs] at hl
  change physicalVelocity δ v (fun s => w s+k*s) t = _
  unfold physicalVelocity at hconst ⊢
  change Real.exp (-(δ / 2) * t) * v + tubeVelocityError δ (fun s => w s+k*s) t =
    v + (Real.exp (-(δ / 2) * t) * 0 + tubeVelocityError δ w t)
  linarith

theorem center_position_shift (δ c t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalPosition δ c (3*δ*c/2) (fun s => w s+(3*δ^2*c/4)*s) t =
      c + physicalPosition δ 0 0 w t := by
  unfold physicalPosition
  simp_rw [center_velocity_shift δ c _ hw, mul_add]
  have hc : Continuous (fun s : ℝ => Real.exp (-(3*δ/2)*(t-s))*(3*δ*c/2)) := by fun_prop
  have hV := physicalVelocity_continuous δ 0 hw
  have hX : Continuous (fun s : ℝ => Real.exp (-(3*δ/2)*(t-s))*physicalVelocity δ 0 w s) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 t) (hX.intervalIntegrable 0 t)]
  rw [mul_zero, zero_add]
  have hi := scalar_variation (3*δ/2) t (fun _ => 3*δ*c/2) (fun _ => c) continuous_const
    continuous_const (fun s => by
      convert hasDerivAt_const s c using 1
      simp; ring)
  dsimp only at hi
  linarith

end XuLargeN
