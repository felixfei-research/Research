import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! The Andréief expansion below is adapted from Felix Dongting Fei,
Research, GinibreWall.lean blob 6c7f7e20e64fb2d11261791c8a78f1263cb34555.
It is redeclared in this work's standalone namespace. -/
open MeasureTheory Finset
noncomputable section
namespace SphericalFH
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
open Equiv
def permSign (s : Perm ι) : ℂ := ((Equiv.Perm.sign s : ℤ) : ℂ)

lemma sign_reindex (σ τ : Perm ι) :
    permSign σ * permSign (τ * σ⁻¹) = permSign τ := by
  calc
    _ = permSign (τ * σ⁻¹ * σ) := by
      simp only [permSign, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
      ring
    _ = _ := by simp

lemma integratedExpansion (G : Matrix ι ι ℂ) :
    (∑ σ : Perm ι, ∑ τ : Perm ι,
      (permSign σ * permSign τ) * ∏ i, G (σ i) (τ i)) =
      (Fintype.card (Perm ι) : ℂ) * G.det := by
  calc
    _ = ∑ _σ : Perm ι, G.det := ?_
    _ = _ := by simp
  
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Matrix.det_transpose G, Matrix.det_apply']
  apply Fintype.sum_equiv (Equiv.mulRight σ⁻¹)
  intro τ
  change (permSign σ * permSign τ) * (∏ i, G (σ i) (τ i)) =
    permSign (τ * σ⁻¹) * ∏ i, G i ((τ * σ⁻¹) i)
  have hs := sign_reindex σ (τ * σ⁻¹)
  have hs' : permSign σ * permSign τ = permSign (τ * σ⁻¹) := by
    rw [← sign_reindex σ τ]
    have t : permSign σ * permSign σ = 1 := by
      unfold permSign
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]
      norm_num
    rw [← mul_assoc,t,one_mul]
  rw [hs']
  congr 1
  rw [← (σ⁻¹ : ι ≃ ι).prod_comp]
  simp [Equiv.Perm.coe_mul]

def vals (f : ι → X → ℂ) (x : ι → X) : Matrix ι ι ℂ := fun i j => f i (x j)
def gram (μ : Measure X) (f g : ι → X → ℂ) : Matrix ι ι ℂ :=
  fun i j => ∫ z, f i z * g j z ∂μ

theorem andreief (μ : Measure X) [SigmaFinite μ] (f g : ι → X → ℂ)
    (hint : ∀ i j, Integrable (fun z => f i z * g j z) μ) :
    ∫ x : ι → X, (vals f x).det * (vals g x).det ∂(Measure.pi fun _ => μ) =
      (Fintype.card (Perm ι) : ℂ) * (gram μ f g).det := by
  let H (σ τ : Perm ι) (x : ι → X) :=
    (permSign σ * permSign τ) * ∏ i, f (σ i) (x i) * g (τ i) (x i)
  have he (x : ι → X) : (vals f x).det * (vals g x).det = ∑ σ, ∑ τ, H σ τ x := by
    simp only [Matrix.det_apply', vals, H]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    unfold permSign
    ring
  have hh (σ τ : Perm ι) : Integrable (H σ τ) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (fun i => hint (σ i) (τ i))).const_mul _
  simp_rw [he]
  rw [integral_finset_sum univ (fun σ _ => integrable_finset_sum _ fun τ _ => hh σ τ)]
  rw [← integratedExpansion (gram μ f g)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum univ (fun τ _ => hh σ τ)]
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only [H, gram]
  rw [MeasureTheory.integral_const_mul,
    integral_fintype_prod_eq_prod (fun i z => f (σ i) z * g (τ i) z)]

end SphericalFH
end
