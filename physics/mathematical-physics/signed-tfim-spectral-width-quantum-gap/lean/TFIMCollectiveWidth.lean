import TFIMCollectiveCasimir
import TFIMSharpRateBridge
import Mathlib.LinearAlgebra.Eigenspace.Matrix

namespace SignedTFIM
open scoped Matrix BigOperators

theorem collectiveInteraction_hermitian (N : Type*) [Fintype N] (w : ℝ) :
    (collectiveInteraction N w).IsHermitian := by
  ext i j
  simp [collectiveInteraction]

theorem exists_hermitian_eigenvalue_of_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (e : ℝ) (z : N → ℝ)
    (hz : z ≠ 0) (he : J *ᵥ z = e • z) : ∃ i, hJ.eigenvalues i = e := by
  have hV : Module.End.HasEigenvector (Matrix.toLin' J) e z :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using he),hz⟩
  have he := Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector hV)
  have hs : e ∈ spectrum ℝ J := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℝ N))]
    exact he
  rw [hJ.spectrum_real_eq_range_eigenvalues] at hs
  exact hs

theorem collectiveInteraction_width {N : ℕ} (hN : 2≤N) (w : ℝ) (hw : 0≤w) :
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    interactionWidth (collectiveInteraction (Fin N) w) (collectiveInteraction_hermitian (Fin N) w) = w := by
  haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let J := collectiveInteraction (Fin N) w
  let hJ := collectiveInteraction_hermitian (Fin N) w
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  have hab : a ≠ b := by exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have hNp : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hmul (z : Fin N → ℝ) (i : Fin N) :
      (J *ᵥ z) i = w/(N:ℝ) * ∑ j, z j := by
    simp [J,collectiveInteraction,Matrix.mulVec,dotProduct,Finset.mul_sum]
  have h1 : ∃ i, hJ.eigenvalues i = w := by
    apply exists_hermitian_eigenvalue_of_mulVec J hJ w (fun _ => 1)
    · intro he
      have := congrFun he a
      norm_num at this
    · funext i
      rw [hmul]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Pi.smul_apply,smul_eq_mul]
      field_simp
  have h0 : ∃ i, hJ.eigenvalues i = 0 := by
    let f := fun i : Fin N => (if i=a then (1:ℝ) else 0)-(if i=b then 1 else 0)
    have hf : ∑ i, f i = 0 := by simp [f,Finset.sum_sub_distrib]
    apply exists_hermitian_eigenvalue_of_mulVec J hJ 0 f
    · intro he
      have hh := congrFun he a
      simp [f,hab] at hh
    · funext i
      rw [hmul,hf,mul_zero,zero_smul]
      rfl
  have hSpec (i) : hJ.eigenvalues i = 0 ∨ hJ.eigenvalues i = w := by
    let z := hJ.eigenvectorBasis i
    let e := hJ.eigenvalues i
    have he (j : Fin N) : w/(N:ℝ)*(∑ x, z x) = e*z j := by
      have h := congrFun (hJ.mulVec_eigenvectorBasis i) j
      exact (hmul (fun x => z x) j).symm.trans h
    by_cases hz : (∑ x, z x)=0
    · left
      by_contra hne
      have hzero : z = 0 := by
        apply WithLp.ofLp_injective
        funext j
        have h := he j
        rw [hz,mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hne
      exact (hJ.eigenvectorBasis.orthonormal.ne_zero i) hzero
    · right
      have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ) (fun j _ => he j)
      rw [← Finset.mul_sum (Finset.univ : Finset (Fin N)) (fun j => z j) e] at hs
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
      have hh : (N:ℝ)*(w/(N:ℝ)*(∑ x, z x)) = w*(∑ x, z x) := by field_simp
      rw [hh] at hs
      exact (mul_right_cancel₀ hz hs).symm
  let s := Finset.univ.image hJ.eigenvalues
  have hS : s.Nonempty := Finset.univ_nonempty.image _
  have hmem0 : 0 ∈ s := by obtain ⟨i,hi⟩ := h0; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hmemw : w ∈ s := by obtain ⟨i,hi⟩ := h1; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hlo : s.min' hS = 0 := by
    apply le_antisymm (Finset.min'_le s _ hmem0)
    apply Finset.le_min'
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rcases hSpec i with h|h <;> rw [h] <;> positivity
  have hhi : s.max' hS = w := by
    apply le_antisymm _ (Finset.le_max' s _ hmemw)
    apply Finset.max'_le
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rcases hSpec i with h|h
    · simpa [h] using hw
    · simp [h]
  change s.max' hS-s.min' hS=w
  rw [hhi,hlo,sub_zero]

#print axioms collectiveInteraction_width
end SignedTFIM
