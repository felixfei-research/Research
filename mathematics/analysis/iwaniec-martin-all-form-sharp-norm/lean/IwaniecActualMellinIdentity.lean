import IwaniecActualHilbertEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual Mellin integration of the literal envelope, (3.4), for all real
p > 2, including u=0. First integrate the three powers on the true
finite support interval; the full positive-radius integral follows by
the zero tail. -/
noncomputable section
open MeasureTheory Set
open scoped Interval RealInnerProductSpace
namespace IwaniecMartin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mellinKernel (p R : ℝ) (X Y : E) : ℝ := R^(p-3) * (L R X Y - D X Y)

theorem u_nonneg (X Y : E) : 0 ≤ u X Y := by
  unfold u s t
  positivity

theorem mellin_kernel_zero_tail (p R : ℝ) (X Y : E) (h : u X Y ≤ R) :
    mellinKernel p R X Y = 0 := by simp [mellinKernel,L,h]

theorem mellin_kernel_on_support (p R : ℝ) (X Y : E) (hR : 0 < R) (hu : R ≤ u X Y) :
    mellinKernel p R X Y = s X Y * R^(p-2) - R^(p-1) - D X Y * R^(p-3) := by
  have hL : L R X Y = F R X Y := by
    unfold L
    split_ifs with h
    · have eq := le_antisymm h hu
      have hf := factor R X Y
      rw [eq, sub_self] at hf
      linarith
    · rfl
  unfold mellinKernel
  rw [hL]
  unfold F
  have hPow1 : R^(p-2) = R^(p-3)*R := by
    rw [show p-2=(p-3)+1 by ring,Real.rpow_add_one hR.ne']
  have hPow2 : R^(p-1) = R^(p-3)*R^2 := by
    rw [show p-1=(p-3)+2 by ring,Real.rpow_add hR,Real.rpow_two]
  rw [hPow1,hPow2]
  ring

theorem literal_mellin_integral (p : ℝ) (hp : 2 < p) (X Y : E) :
    (∫ R in (0:ℝ)..u X Y, mellinKernel p R X Y) =
      s X Y * (u X Y)^(p-1)/(p-1) - (u X Y)^p/p - D X Y * (u X Y)^(p-2)/(p-2) := by
  let U := u X Y
  have hu : 0 ≤ U := u_nonneg X Y
  let g : ℝ → ℝ := fun R => s X Y * R^(p-2) - R^(p-1) - D X Y * R^(p-3)
  have hcong : (∫ R in (0:ℝ)..U, mellinKernel p R X Y) = ∫ R in (0:ℝ)..U, g R := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with R hR
    rw [uIoc_of_le hu] at hR
    exact mellin_kernel_on_support p R X Y hR.1 hR.2
  have i1 : IntervalIntegrable (fun R : ℝ => R^(p-2)) volume 0 U :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun R : ℝ => R^(p-1)) volume 0 U :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i3 : IntervalIntegrable (fun R : ℝ => R^(p-3)) volume 0 U :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  change (∫ R in (0:ℝ)..U, mellinKernel p R X Y) = _
  rw [hcong]
  dsimp [g]
  rw [intervalIntegral.integral_sub ((i1.const_mul _).sub i2) (i3.const_mul _),
      intervalIntegral.integral_sub (i1.const_mul _) i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p-2)),
      integral_rpow (Or.inl (by linarith : -1 < p-1)),
      integral_rpow (Or.inl (by linarith : -1 < p-3))]
  rw [show p-2+1=p-1 by ring,show p-1+1=p by ring,show p-3+1=p-2 by ring]
  rw [Real.zero_rpow (by linarith : p-1 ≠ 0),Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow (by linarith : p-2 ≠ 0)]
  dsimp [U]
  ring

theorem literal_mellin_identity (p : ℝ) (hp : 2 < p) (X Y : E) :
    (∫ R in (0:ℝ)..u X Y, mellinKernel p R X Y) =
      (u X Y)^(p-1)*((p-1)*t X Y-s X Y)/(p*(p-1)*(p-2)) := by
  rw [literal_mellin_integral p hp]
  let U := u X Y
  by_cases hU : U=0
  · change U=0 at hU
    change s X Y * U^(p-1)/(p-1) - U^p/p - D X Y * U^(p-2)/(p-2) =
      U^(p-1)*((p-1)*t X Y-s X Y)/(p*(p-1)*(p-2))
    rw [hU,Real.zero_rpow (by linarith : p-1≠0),Real.zero_rpow (by linarith : p≠0),Real.zero_rpow (by linarith : p-2≠0)]
    simp
  · have hUp : 0 < U := lt_of_le_of_ne (u_nonneg X Y) (Ne.symm hU)
    have hP1 : U^(p-1)=U^(p-2)*U := by rw [show p-1=(p-2)+1 by ring, Real.rpow_add_one hUp.ne']
    have hP2 : U^p=U^(p-2)*U^2 := by
      calc U^p=U^((p-2)+2) := by congr 1 <;> ring
           _=U^(p-2)*U^2 := by rw [Real.rpow_add hUp,Real.rpow_two]
    change s X Y * U^(p-1)/(p-1) - U^p/p - D X Y * U^(p-2)/(p-2) =
      U^(p-1)*((p-1)*t X Y-s X Y)/(p*(p-1)*(p-2))
    rw [hP1,hP2,D_formula]
    field_simp [show p ≠ 0 by linarith,show p-1 ≠ 0 by linarith,show p-2 ≠ 0 by linarith]
    dsimp [U,u]
    ring

#print axioms IwaniecMartin.mellin_kernel_zero_tail
#print axioms IwaniecMartin.mellin_kernel_on_support
#print axioms IwaniecMartin.literal_mellin_integral
#print axioms IwaniecMartin.literal_mellin_identity
end IwaniecMartin
