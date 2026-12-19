import XuWedgeTubeGeometry

open MeasureTheory Set
open scoped Interval ENNReal
namespace XuLargeN

theorem physical_transport_tube (a b a' b' e t : ℝ) (e0 : 0≤e) (ht : t∈Icc (0:ℝ) 1)
    (u v : ℝ→ℝ) (hu : Continuous u) (hv : Continuous v)
    (he : ∀ s∈Icc (0:ℝ) 1, |u s-v s|≤e) :
    |physicalPosition 1 a b u t - physicalPosition 1 a' b' v t| ≤ |a-a'|+|b-b'|+2*e := by
  have hx : 0 ≤ t := ht.1
  let K (s : ℝ) := Real.exp (-(3*(1:ℝ)/2)*(t-s))
  let F (s : ℝ) := K s * Real.exp (-((1:ℝ)/2)*s)
  have Kc : Continuous K := by unfold K; fun_prop
  have Fc : Continuous F := by unfold F; fun_prop
  have hC := tubeVelocityError_continuous (δ := 1) (hu.sub hv)
  have hA : Continuous (fun s => K s * tubeVelocityError 1 (u-v) s) := Kc.mul hC
  have V (s : ℝ) : physicalVelocity 1 b u s - physicalVelocity 1 b' v s =
      Real.exp (-((1:ℝ)/2)*s)*(b-b') + tubeVelocityError 1 (u-v) s := by
    rw [physicalVelocity,physicalVelocity,show u-v = (fun s=>u s-v s) from rfl,tubeVelocity_sub 1 s hu hv]
    ring
  have E :
      physicalPosition 1 a b u t - physicalPosition 1 a' b' v t =
        Real.exp (-(3*(1:ℝ)/2)*t)*(a-a') +
          (∫ s in 0..t, F s)*(b-b') + tubePositionError 1 (u-v) t := by
    unfold physicalPosition
    change Real.exp (-(3*(1:ℝ)/2)*t)*a + (∫ s in 0..t,K s*physicalVelocity 1 b u s) -
      (Real.exp (-(3*(1:ℝ)/2)*t)*a' + (∫ s in 0..t,K s*physicalVelocity 1 b' v s)) = _
    have c (q : ℝ) (w : ℝ→ℝ) (hw : Continuous w) :
        Continuous (fun s => K s * physicalVelocity 1 q w s) := by
      have H : Continuous (tubeVelocityError 1 w) := tubeVelocityError_continuous hw
      unfold physicalVelocity
      fun_prop
    rw [show ∀ (A B C D : ℝ), A+B-(C+D) = (A-C)+(B-D) by intros; ring]
    rw [← intervalIntegral.integral_sub ((c b u hu).intervalIntegrable 0 t)
      ((c b' v hv).intervalIntegrable 0 t)]
    have eq (s : ℝ) : K s*physicalVelocity 1 b u s - K s*physicalVelocity 1 b' v s =
        F s*(b-b')+K s*tubeVelocityError 1 (u-v) s := by rw [←mul_sub,V]; unfold F; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (Fc.mul continuous_const |>.intervalIntegrable 0 t) (hA.intervalIntegrable 0 t),
      intervalIntegral.integral_mul_const]
    unfold tubePositionError K
    ring
  have hF (s : ℝ) (hs : s∈Icc (0:ℝ) t) : 0 ≤ F s ∧ F s ≤ 1 := by
    have K1 : K s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    have D1 : Real.exp (-((1:ℝ)/2)*s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact ⟨by dsimp [F,K]; positivity,mul_le_mul K1 D1 (Real.exp_nonneg _) zero_le_one |>.trans_eq (by norm_num)⟩
  have A1 : |∫ s in 0..t,F s| ≤ 1 := by
    have H := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) hx
    have I := intervalIntegral.integral_mono_on (μ := volume) hx (Fc.abs.intervalIntegrable 0 t)
      ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).intervalIntegrable 0 t) (fun s hs => by
        rw [abs_of_nonneg (hF s hs).1]; exact (hF s hs).2)
    simpa using (show ‖∫ s in 0..t,F s‖ ≤ 1 from
      H.trans (by simpa using I.trans (by simpa using ht.2)))
  rw [E]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) A1
  · exact (actual_tube_errors 1 (by constructor <;> norm_num) e e0 (u-v) (hu.sub hv) he t ht).2

end XuLargeN
