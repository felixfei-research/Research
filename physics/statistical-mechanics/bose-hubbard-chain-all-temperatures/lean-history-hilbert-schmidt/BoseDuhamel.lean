import BoseDoubledHamiltonian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped Matrix Matrix.Norms.Operator
open MeasureTheory intervalIntegral
noncomputable section
namespace BoseTransfer
open NormedSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matExp (A : Matrix ι ι ℝ) (t : ℝ) := exp ℝ (t • A)

theorem matExp_continuous (A : Matrix ι ι ℝ) : Continuous (matExp A) :=
  (show Differentiable ℝ (matExp A) from fun t =>
    (hasDerivAt_exp_smul_const A t).differentiableAt).continuous

theorem matExp_duhamel (A B : Matrix ι ι ℝ) (T : ℝ) :
    matExp (A+B) T = matExp A T +
      ∫ t in 0..T, matExp A (T-t) * B * matExp (A+B) t := by
  let f (x : ℝ) := matExp A (T-x)*matExp (A+B) x
  let g (x : ℝ) := matExp A (T-x)*B*matExp (A+B) x
  have he (x : ℝ) : HasDerivAt (fun t => matExp A (T-t))
      (-(matExp A (T-x)*A)) x := by
    have h : HasDerivAt (fun u : ℝ => T-u) (-1) x := by
      simpa using ((hasDerivAt_const x T).sub (hasDerivAt_id x))
    convert (hasDerivAt_exp_smul_const A (T-x)).scomp x h using 1
    simp [matExp]
  have he₂ (x : ℝ) : HasDerivAt (matExp (A+B)) ((A+B)*matExp (A+B) x) x :=
    hasDerivAt_exp_smul_const' (A+B) x
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    convert (he x).mul (he₂ x) using 1
    dsimp [g]
    noncomm_ring
  have hg : Continuous g := ((matExp_continuous A).comp
    (continuous_const.sub continuous_id)).mul continuous_const |>.mul (matExp_continuous (A+B))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hg.intervalIntegrable 0 T)
  change (∫ x in 0..T, g x) = f T - f 0 at h
  simp [f,matExp] at h
  rw [← smul_add] at h
  change (∫ x in 0..T, g x) = matExp (A+B) T - matExp A T at h
  change matExp (A+B) T = matExp A T + ∫ x in 0..T, g x
  rw [h,add_sub_cancel]
end BoseTransfer
