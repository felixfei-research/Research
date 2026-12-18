import MultiIntegrability
import ZoomPartition
noncomputable section
namespace SphericalFH
open scoped ComplexConjugate
theorem exact_spherical_eq5_distinct {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (hc : Function.Injective c)
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k < 2) :
    sphericalMoment (N := N) (sphericalInserted N γ c) /
      sphericalMoment (N := N) (sphericalCapped N (chargeSum γ)) =
        Complex.ofReal ((locationPrefactor N γ c)^N) * (capNormalizedGram N γ c).det :=
  exact_spherical_eq5 N hN γ c (fun k => (hγ k).1)
    (fun i j => multiMono_integrable hN γ c i j hc hγ)
#print axioms SphericalFH.exact_spherical_eq5_distinct
end SphericalFH
end

noncomputable section
namespace SphericalFH

def capScale (N : ℕ) (a : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (capNorm N a i))⁻¹)

def compressionDelta {ι : Type*} [Fintype ι] (N : ℕ)
    (γ : ι → ℝ) (c : ι → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  capScale N (chargeSum γ) *
    (originalGram (multiWeight N γ c) - originalGram (capWeight N (chargeSum γ))) *
    capScale N (chargeSum γ)

theorem capScale_gram_capScale (N : ℕ) (a : ℝ) (hd : ∀ i : Fin N, 0 < capNorm N a i) :
    capScale N a * originalGram (capWeight N a) * capScale N a = 1 := by
  rw [capGram_diagonal, capScale, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    let r : ℂ := Complex.ofReal (Real.sqrt (capNorm N a i))
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hd i)).ne'
    have hsq : r * r = Complex.ofReal (capNorm N a i) := by
      dsimp [r]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
    simp only [Complex.ofReal_inv]
    change r⁻¹ * Complex.ofReal (capNorm N a i) * r⁻¹ = 1
    rw [← hsq]
    field_simp
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]

theorem capNormalizedGram_eq_one_add {ι : Type*} [Fintype ι] (N : ℕ)
    (γ : ι → ℝ) (c : ι → ℂ) (hd : ∀ i : Fin N, 0 < capNorm N (chargeSum γ) i) :
    capNormalizedGram N γ c = 1 + compressionDelta N γ c := by
  unfold compressionDelta
  rw [← capScale_gram_capScale N (chargeSum γ) hd, mul_sub, sub_mul, add_sub_cancel]
  rfl
#print axioms SphericalFH.capNormalizedGram_eq_one_add
end SphericalFH
end

noncomputable section
namespace SphericalFH
open scoped BigOperators
theorem exact_spherical_eq5_one_add {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (hc : Function.Injective c)
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k < 2) :
    sphericalMoment (N := N) (sphericalInserted N γ c) /
      sphericalMoment (N := N) (sphericalCapped N (chargeSum γ)) =
        Complex.ofReal ((locationPrefactor N γ c)^N) * (1 + compressionDelta N γ c).det := by
  have ha : 0 ≤ chargeSum γ := div_nonneg (Finset.sum_nonneg fun k _ => (hγ k).1) (by norm_num)
  have hd (i : Fin N) : 0 < capNorm N (chargeSum γ) i :=
    capNorm_pos_of_gram_integrable (chargeSum γ) i (cap_mixed_integrable N hN _ ha i i)
  rw [← capNormalizedGram_eq_one_add N γ c hd]
  exact exact_spherical_eq5_distinct N hN γ c hc hγ
#print axioms SphericalFH.exact_spherical_eq5_one_add
end SphericalFH
end
