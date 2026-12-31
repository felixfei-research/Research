import VBParseval
open Set Function Filter MeasureTheory AddCircle
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse

theorem vb_deriv_periodic {f : ℝ→ℂ} (hs : Differentiable ℝ f) (hp : Periodic f period) :
    Periodic (deriv f) period := by
  intro x
  have H : HasDerivAt (fun y : ℝ=>y+period) 1 x := (hasDerivAt_id x).add_const period
  have A := (hs (x+period)).hasDerivAt.scomp x H
  have B := (hs x).hasDerivAt
  have h : (f ∘ fun y=>y+period)=f := funext hp
  rw [h] at A
  simpa using A.unique B

theorem vb_H1_parseval {f : ℝ→ℂ} (hs : ContDiff ℝ ∞ f) (hp : Periodic f period) :
    normSq 1 f=ENNReal.ofReal (vbL2 f+vbL2 (deriv f)) := by
  have hd := hs.continuous_deriv (by simp)
  have hdp := vb_deriv_periodic (hs.differentiable (by simp)) hp
  have hcoeff (k : ℤ) : ‖coeff (deriv f) k‖^2=(k:ℝ)^2*‖coeff f k‖^2 := by
    rw [fourier_by_parts _ _ k hd (fun x=>(hs.differentiable (by simp) x).hasDerivAt) hp,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,mul_pow,sq_abs]
  rw [ENNReal.ofReal_add (vb_L2_nonneg _) (vb_L2_nonneg _),←vb_parseval_ennreal hs.continuous hp,←vb_parseval_ennreal hd hdp]
  unfold normSq
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro k
  simp only [coeffWeight,Real.rpow_zero,Real.rpow_one,one_mul,hcoeff]
  rw [←ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  congr 1
  ring

def vbLowFun (n : ℕ) (f : ℝ→ℂ) (x : ℝ) :=
  ∑ k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), coeff f k*vbCharacter k x

def vbHighFun (n : ℕ) (f : ℝ→ℂ) (x : ℝ) := f x-vbLowFun n f x

theorem vb_low_smooth (n : ℕ) (f : ℝ→ℂ) : ContDiff ℝ ∞ (vbLowFun n f) :=
  ContDiff.sum (fun k _=>contDiff_const.mul (vb_character_smooth k))

theorem vb_low_periodic (n : ℕ) (f : ℝ→ℂ) : Periodic (vbLowFun n f) period := by
  intro x
  unfold vbLowFun
  apply Finset.sum_congr rfl
  intro k hk
  rw [show vbCharacter k (x+period)=vbCharacter k x from vb_character_periodic k x]

theorem vb_coeff_low (n : ℕ) (f : ℝ→ℂ) (k : ℤ) :
    coeff (vbLowFun n f) k=vbLow n (coeff f) k := by
  unfold vbLowFun vbLow
  rw [vb_coeff_sum _ _ (fun k _=>continuous_const.mul (vb_character_smooth k).continuous)]
  simp_rw [coeff_mul_const,vb_coeff_character,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  have h : k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) ↔ k.natAbs≤n := by simp; omega
  simp only [h]

theorem vb_coeff_sub {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    coeff (fun x=>f x-g x) k=coeff f k-coeff g k := by
  unfold coeff
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((hf.mul (show Continuous (twist k) by unfold twist; fun_prop)).intervalIntegrable ..) ((hg.mul (show Continuous (twist k) by unfold twist; fun_prop)).intervalIntegrable ..)]
  ring

theorem vb_coeff_high {f : ℝ→ℂ} (hf : Continuous f) (n : ℕ) (k : ℤ) :
    coeff (vbHighFun n f) k=vbHigh n (coeff f) k := by
  unfold vbHighFun vbHigh
  rw [vb_coeff_sub hf (vb_low_smooth n f).continuous,vb_coeff_low]
  unfold vbLow
  split <;> simp

#print axioms vb_H1_parseval
#print axioms vb_coeff_low
#print axioms vb_coeff_high
end VirasoroFull
