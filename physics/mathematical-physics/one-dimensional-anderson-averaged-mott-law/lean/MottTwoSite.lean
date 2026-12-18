import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

open Matrix
open scoped Matrix
namespace Mott

variable {F i j : Type*} [Field F] [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- The resolvent-depleted kernel is a graph, not merely a determinant relation. -/
theorem blockKernel_iff (A : Matrix i i F) (C : Matrix i j F)
    (B : Matrix j i F) (D : Matrix j j F) (hD : IsUnit D.det)
    (v : i ⊕ j → F) :
    fromBlocks A C B D *ᵥ v = 0 ↔
      (A - C * (D⁻¹ * B)) *ᵥ (v ∘ Sum.inl) = 0 ∧
        v ∘ Sum.inr = -(D⁻¹ *ᵥ (B *ᵥ (v ∘ Sum.inl))) := by
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hL (u : j → F) : D⁻¹ *ᵥ (D *ᵥ u) = u := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hD, one_mulVec]
  have hR (u : j → F) : D *ᵥ (D⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec]
  have hall : fromBlocks A C B D *ᵥ v = 0 ↔
      A *ᵥ x + C *ᵥ y = 0 ∧ B *ᵥ x + D *ᵥ y = 0 := by
    rw [fromBlocks_mulVec]
    constructor
    · intro h
      exact ⟨funext fun a => congrFun h (Sum.inl a), funext fun a => congrFun h (Sum.inr a)⟩
    · rintro ⟨h1,h2⟩
      funext a
      cases a with
      | inl a => exact congrFun h1 a
      | inr a => exact congrFun h2 a
  have hbot : B *ᵥ x + D *ᵥ y = 0 ↔ y = -(D⁻¹ *ᵥ (B *ᵥ x)) := by
    constructor
    · intro h
      have h' := congrArg (fun t => D⁻¹ *ᵥ t) h
      simp only [mulVec_add, mulVec_zero, hL] at h'
      exact eq_neg_of_add_eq_zero_right h'
    · intro h
      rw [h, mulVec_neg, hR, add_neg_cancel]
  rw [hall, hbot]
  change (_ ∧ y = _) ↔ (_ ∧ y = _)
  apply and_congr_left
  intro hy
  rw [hy, mulVec_neg, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [sub_eq_add_neg, x]

/-- The kernel equivalence projects onto the marked coordinates. Its inverse fills
the depleted coordinates with the negative depleted resolvent response. -/
noncomputable def blockKernelEquiv (A : Matrix i i F) (C : Matrix i j F)
    (B : Matrix j i F) (D : Matrix j j F) (hD : IsUnit D.det) :
    LinearMap.ker (fromBlocks A C B D).mulVecLin ≃ₗ[F]
      LinearMap.ker (A - C * (D⁻¹ * B)).mulVecLin where
  toFun v := ⟨v.val ∘ Sum.inl, (blockKernel_iff A C B D hD v.val).mp v.property |>.1⟩
  invFun x := ⟨Sum.elim x.val (-(D⁻¹ *ᵥ (B *ᵥ x.val))),
    (blockKernel_iff A C B D hD _).mpr ⟨x.property, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext a
    cases a with
    | inl a => rfl
    | inr a =>
      exact (congrFun ((blockKernel_iff A C B D hD v.val).mp v.property).2 a).symm
  right_inv x := Subtype.ext rfl
  map_add' v w := Subtype.ext rfl
  map_smul' c v := Subtype.ext rfl

theorem blockShift (A : Matrix i i F) (C : Matrix i j F) (B : Matrix j i F)
    (D : Matrix j j F) (z : F) :
    fromBlocks A C B D - z • (1 : Matrix (i ⊕ j) (i ⊕ j) F) =
      fromBlocks (A - z • 1) C B (D - z • 1) := by
  rw [← fromBlocks_one]
  ext a b
  cases a <;> cases b <;> simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

/-- Complex two-marked-site Hamiltonian shifted by a real energy. The two-site
block may in particular be the diagonal matrix of the two site-energies. -/
noncomputable def twoSiteEigenEquiv {j : Type*} [Fintype j] [DecidableEq j]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix j (Fin 2) ℂ)
    (D : Matrix j j ℂ) (z : ℝ)
    (hD : IsUnit (D - (z : ℂ) • (1 : Matrix j j ℂ)).det) :
    LinearMap.ker (fromBlocks A Bᴴ B D - (z : ℂ) • 1).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker
        (A - (z : ℂ) • 1 - Bᴴ * ((D - (z : ℂ) • 1)⁻¹ * B)).mulVecLin :=
  by
    rw [blockShift]
    exact blockKernelEquiv _ _ _ _ hD

theorem twoSite_eigen_iff {j : Type*} [Fintype j] [DecidableEq j]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix j (Fin 2) ℂ)
    (D : Matrix j j ℂ) (z : ℝ)
    (hD : IsUnit (D - (z : ℂ) • (1 : Matrix j j ℂ)).det)
    (v : Fin 2 ⊕ j → ℂ) :
    fromBlocks A Bᴴ B D *ᵥ v = (z : ℂ) • v ↔
      (A - (z : ℂ) • 1 - Bᴴ * ((D - (z : ℂ) • 1)⁻¹ * B)) *ᵥ
        (v ∘ Sum.inl) = 0 ∧
      v ∘ Sum.inr = -((D - (z : ℂ) • 1)⁻¹ *ᵥ (B *ᵥ (v ∘ Sum.inl))) := by
  have h := blockKernel_iff (A - (z : ℂ) • 1) Bᴴ B (D - (z : ℂ) • 1) hD v
  rw [← blockShift, sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero] at h
  exact h

#print axioms twoSite_eigen_iff
#print axioms blockKernel_iff
#print axioms blockKernelEquiv
#print axioms twoSiteEigenEquiv

end Mott
