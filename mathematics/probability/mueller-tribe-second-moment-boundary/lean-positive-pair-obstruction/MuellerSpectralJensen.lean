import MuellerAnnularRayleigh
import Mathlib.Analysis.SpecialFunctions.Exponential
open Set MeasureTheory Filter
open scoped Topology
namespace MuellerPair

theorem real_exp_integral_jensen (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ}
    (hI : Integrable (fun x => x) ν) (hE : Integrable (fun x => Real.exp (t*x)) ν) :
    Real.exp (t*(∫ x,x ∂ν)) ≤ ∫ x,Real.exp (t*x) ∂ν := by
  let m := ∫ x,x ∂ν
  have hu : ν.real univ=1 := by simp [measureReal_def]
  have hi : Integrable (fun x => Real.exp (t*m)*(1+(t*x-t*m))) ν :=
    ((integrable_const _).add ((hI.const_mul t).sub (integrable_const _))).const_mul _
  have he (x : ℝ) : Real.exp (t*m)*(1+(t*x-t*m)) ≤ Real.exp (t*x) := by
    have h := (Real.add_one_le_exp (t*x-t*m))
    have hp := mul_le_mul_of_nonneg_left h (Real.exp_pos (t*m)).le
    rw [←Real.exp_add,show t*m+(t*x-t*m)=t*x by ring] at hp
    simpa only [add_comm (t*x-t*m) (1:ℝ)] using hp
  have hd : Integrable (fun x : ℝ => t*x-t*m) ν := (hI.const_mul t).sub (integrable_const _)
  have hz : (∫ x,t*x-t*m ∂ν)=0 := by
    rw [integral_sub (hI.const_mul t) (integrable_const _),integral_const_mul,integral_const,
      hu,one_smul]
    simp [m]
  have h1 : (∫ x,1+(t*x-t*m) ∂ν)=1 := by
    rw [integral_add (integrable_const _) hd,integral_const,hu,one_smul,hz,add_zero]
  have h := integral_mono hi hE he
  rwa [integral_const_mul,h1,mul_one] at h

theorem spectral_expectation_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] {t c ε : ℝ}
    (ht : 0≤t) (hE : Integrable (fun x => Real.exp (t*x)) ν)
    (hI : Integrable (fun x => x) ν) (hRay : c*ε^(-2:ℝ)≤∫ x,x ∂ν) :
    Real.exp (c*t*ε^(-2:ℝ)) ≤ ∫ x,Real.exp (t*x) ∂ν := by
  refine le_trans ?_ (real_exp_integral_jensen ν hI hE)
  apply Real.exp_le_exp.mpr
  simpa only [mul_assoc,mul_comm c t] using mul_le_mul_of_nonneg_left hRay ht

end MuellerPair
