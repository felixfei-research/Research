import MZTick
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators Matrix.Norms.Operator
namespace MZCompletion

noncomputable def poissonWeight (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r^k / k.factorial

theorem poisson_mass (r : ℝ) : HasSum (poissonWeight r) 1 := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r).const_smul (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, smul_eq_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  convert hs using 1
  funext k
  simp [poissonWeight,smul_eq_mul,div_eq_mul_inv]
  ring

noncomputable def rate {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h : ℝ) : Matrix I I ℝ :=
  h⁻¹ • (S-1)

noncomputable def transition {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) : Matrix I I ℝ :=
  NormedSpace.exp ℝ (t • rate S h)

theorem transition_continuous {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h : ℝ) : Continuous (transition S h) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem transition_zero {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h : ℝ) : transition S h 0 = 1 := by simp [transition]

theorem transition_add {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t u : ℝ) :
    transition S h (t+u) = transition S h t * transition S h u := by
  unfold transition
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute
  change (t • rate S h) * (u • rate S h) = (u • rate S h) * (t • rate S h)
  simp [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm t u]

theorem poissonized_matrix {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) :
    HasSum (fun k => poissonWeight (t/h) k • (S ^ k)) (transition S h t) := by
  let r := t/h
  have hS := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • S)).const_smul
    (Real.exp (-r))
  have hterm (k : ℕ) :
      Real.exp (-r) • ((k.factorial : ℝ)⁻¹ • (r • S)^k) =
        poissonWeight r k • S^k := by
    rw [smul_pow,smul_smul,smul_smul,poissonWeight]
    congr 1
    ring
  simp_rw [hterm] at hS
  have hcomm : Commute (algebraMap ℝ (Matrix I I ℝ) (-r)) (r • S) :=
    Algebra.commutes _ _
  have hdec : t • rate S h = algebraMap ℝ (Matrix I I ℝ) (-r) + r • S := by
    simp [rate,smul_smul,div_eq_mul_inv,r,smul_sub,Algebra.algebraMap_eq_smul_one,neg_smul,
      sub_eq_neg_add]
  have hh : transition S h t = Real.exp (-r) • NormedSpace.exp ℝ (r • S) := by
    rw [transition,hdec,NormedSpace.exp_add_of_commute hcomm,
      ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]
  rwa [hh]

theorem transition_entry_hasSum {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) (a b : I) :
    HasSum (fun k => poissonWeight (t/h) k * (S^k) a b) (transition S h t a b) := by
  let f : Matrix I I ℝ →+ ℝ := { toFun := fun M => M a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Continuous f := by
    change Continuous (fun M : I → I → ℝ => M a b)
    exact (continuous_apply b).comp (continuous_apply a)
  simpa [f] using (poissonized_matrix S h t).map f hf

end MZCompletion
