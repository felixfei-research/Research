import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open scoped BigOperators ENNReal
namespace GWFringe

noncomputable def wordWeight {I : Type*} [Fintype I] (p : ℕ → ℝ≥0∞) (x : I → ℕ) : ℝ≥0∞ :=
  ∏ i, p (x i)

theorem wordWeight_perm {I : Type*} [Fintype I] (p : ℕ → ℝ≥0∞)
    (e : Equiv.Perm I) (x : I → ℕ) :
    wordWeight p (x ∘ e) = wordWeight p x := by
  exact Equiv.prod_comp e (fun i => p (x i))

theorem weighted_tsum_perm {I : Type*} [Fintype I] (p : ℕ → ℝ≥0∞)
    (e : Equiv.Perm I) (F : (I → ℕ) → ℝ≥0∞) :
    (∑' x, wordWeight p x * F (x ∘ e)) = ∑' x, wordWeight p x * F x := by
  let E : (I → ℕ) ≃ (I → ℕ) :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := by intro x; funext i; simp [Function.comp_def]
      right_inv := by intro x; funext i; simp [Function.comp_def] }
  simpa only [show ∀ x, wordWeight p (E x) = wordWeight p x from wordWeight_perm p e]
    using E.tsum_eq (fun x => wordWeight p x * F x)

#print axioms weighted_tsum_perm
end GWFringe
