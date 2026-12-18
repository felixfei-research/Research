import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace SignedTFIM
open scoped BigOperators

noncomputable def tiltWeight {Ω : Type*} (w b : Ω → ℝ) (t : ℝ) (s : Ω) :=
  w s*Real.exp (t*b s)

noncomputable def partitionTilt {Ω : Type*} [Fintype Ω] (w b : Ω → ℝ) (t : ℝ) :=
  ∑ s, tiltWeight w b t s

noncomputable def tiltedMean {Ω : Type*} [Fintype Ω] (w b a : Ω → ℝ) (t : ℝ) :=
  (∑ s, tiltWeight w b t s*a s)/partitionTilt w b t

noncomputable def tiltedCovariance {Ω : Type*} [Fintype Ω] (w b a : Ω → ℝ) (t : ℝ) :=
  tiltedMean w b (fun s => a s*b s) t - tiltedMean w b a t * tiltedMean w b b t

theorem partitionTilt_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w b : Ω → ℝ)
    (hw : ∀ s, 0 < w s) (t : ℝ) : 0 < partitionTilt w b t :=
  Finset.sum_pos (fun s _ => mul_pos (hw s) (Real.exp_pos _)) Finset.univ_nonempty

theorem tiltWeight_hasDerivAt {Ω : Type*} (w b : Ω → ℝ) (s : Ω) (t : ℝ) :
    HasDerivAt (fun r => tiltWeight w b r s) (tiltWeight w b t s*b s) t := by
  have H := ((Real.hasDerivAt_exp (t*b s)).comp t ((hasDerivAt_id t).mul_const (b s))).const_mul (w s)
  simpa only [Function.comp_apply,id_eq,one_mul,tiltWeight,mul_assoc] using H

theorem partitionTilt_hasDerivAt {Ω : Type*} [Fintype Ω] (w b : Ω → ℝ) (t : ℝ) :
    HasDerivAt (partitionTilt w b) (∑ s, tiltWeight w b t s*b s) t :=
  HasDerivAt.fun_sum (fun s _ => tiltWeight_hasDerivAt w b s t)

theorem logPartitionTilt_hasDerivAt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w b : Ω → ℝ) (hw : ∀ s, 0 < w s) (t : ℝ) :
    HasDerivAt (fun r => Real.log (partitionTilt w b r)) (tiltedMean w b b t) t := by
  have H := (partitionTilt_hasDerivAt w b t).log (partitionTilt_pos w b hw t).ne'
  simpa [tiltedMean,mul_comm] using H

theorem tiltedMean_hasDerivAt_covariance {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w b a : Ω → ℝ) (hw : ∀ s, 0 < w s) (t : ℝ) :
    HasDerivAt (tiltedMean w b a) (tiltedCovariance w b a t) t := by
  have HD : HasDerivAt (fun r => ∑ s, tiltWeight w b r s*a s)
      (∑ s, tiltWeight w b t s*(a s*b s)) t := by
    convert HasDerivAt.fun_sum (fun s (_ : s ∈ Finset.univ) =>
      (tiltWeight_hasDerivAt w b s t).mul_const (a s)) using 1
    exact Finset.sum_congr rfl (fun s _ => by ring)
  convert HD.div (partitionTilt_hasDerivAt w b t) (partitionTilt_pos w b hw t).ne' using 1
  unfold tiltedCovariance tiltedMean
  field_simp [(partitionTilt_pos w b hw t).ne']

/-- Derivative in a Gaussian field coordinate is scaled by sqrt δ, producing
    the exact covariance entry δCov in the conditional log-partition Hessian. -/
theorem scaledTiltedMean_hasDerivAt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w b a : Ω → ℝ) (hw : ∀ s, 0 < w s) (r t : ℝ) :
    HasDerivAt (fun x => r*tiltedMean w b a (r*x))
      (r^2*tiltedCovariance w b a (r*t)) t := by
  have H := ((tiltedMean_hasDerivAt_covariance w b a hw (r*t)).comp t
    ((hasDerivAt_id t).const_mul r)).const_mul r
  convert H using 1
  simp
  ring

#print axioms logPartitionTilt_hasDerivAt
#print axioms tiltedMean_hasDerivAt_covariance
#print axioms scaledTiltedMean_hasDerivAt
end SignedTFIM
