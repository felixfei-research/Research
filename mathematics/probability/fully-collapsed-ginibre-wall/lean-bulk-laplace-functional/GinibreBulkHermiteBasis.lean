import GinibreBulkHermiteComplex
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GinibreWall

abbrev BulkL2 := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def bulkHermiteValue (N : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (bulkGaussian N x * pN N k x / Real.sqrt (wallNorm N k) : ℝ)

lemma bulkHermiteValue_memLp (N : ℝ) (hN : 0 < N) (k : ℕ) :
    MemLp (bulkHermiteValue N k) 2 volume := by
  have hh : MemLp (fun x : ℝ => bulkGaussian N x * pN N k x / Real.sqrt (wallNorm N k)) 2 volume := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      (bulkGaussian_hermite_memLp N hN k).const_mul (Real.sqrt (wallNorm N k))⁻¹
  exact hh.continuousLinearMap_comp Complex.ofRealCLM

noncomputable def bulkHermiteVector (N : ℝ) (hN : 0 < N) (k : ℕ) : BulkL2 :=
  (bulkHermiteValue_memLp N hN k).toLp _

theorem bulkHermiteVector_orthonormal (N : ℝ) (hN : 0 < N) :
    Orthonormal ℂ (bulkHermiteVector N hN) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have aeJ := (bulkHermiteValue_memLp N hN j).coeFn_toLp
  have aeK := (bulkHermiteValue_memLp N hN k).coeFn_toLp
  have hpt : (fun x => ⟪bulkHermiteVector N hN j x, bulkHermiteVector N hN k x⟫_ℂ) =ᵐ[volume]
      fun x => ((pN N j x * pN N k x * Real.exp (-N*x^2) /
        (Real.sqrt (wallNorm N j) * Real.sqrt (wallNorm N k)) : ℝ) : ℂ) := by
    filter_upwards [aeJ, aeK] with x hj hk
    change bulkHermiteVector N hN j x = _ at hj
    change bulkHermiteVector N hN k x = _ at hk
    rw [hj, hk]
    simp only [RCLike.inner_apply, bulkHermiteValue, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hx : bulkGaussian N x * bulkGaussian N x = Real.exp (-N*x^2) := by
      unfold bulkGaussian
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_mul_div_comm, ← hx]
    congr 1 <;> ring
  rw [integral_congr_ae hpt]
  have haux : (∫ x : ℝ, ((pN N j x * pN N k x * Real.exp (-N*x^2) /
        (Real.sqrt (wallNorm N j) * Real.sqrt (wallNorm N k)) : ℝ) : ℂ)) = _ :=
    integral_ofReal (𝕜 := ℂ)
  refine haux.trans ?_
  have hh := integral_div (μ := (volume : Measure ℝ))
    (Real.sqrt (wallNorm N j) * Real.sqrt (wallNorm N k))
    (fun x => pN N j x * pN N k x * Real.exp (-N*x^2))
  refine (congrArg Complex.ofReal hh).trans ?_
  rw [pN_orthog N hN]
  by_cases h : j = k
  · subst j
    simp only [if_true]
    rw [normalization N hN]
    change ((wallNorm N k / (Real.sqrt (wallNorm N k)*Real.sqrt (wallNorm N k)) : ℝ) : ℂ) = 1
    rw [← sq, Real.sq_sqrt (wallNorm_pos N hN k).le, div_self (wallNorm_pos N hN k).ne']
    norm_num
  · simp [h]

theorem bulkHermiteVector_perp_zero (N : ℝ) (hN : 0 < N) :
    (Submodule.span ℂ (Set.range (bulkHermiteVector N hN)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have ho (k : ℕ) : ⟪bulkHermiteVector N hN k, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
  have hm (k : ℕ) : ∫ x : ℝ, f x * (bulkGaussian N x * pN N k x : ℝ) = 0 := by
    let s := Real.sqrt (wallNorm N k)
    have hne : (s : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (wallNorm_pos N hN k)).ne'
    have hpt : (fun x => ⟪bulkHermiteVector N hN k x, f x⟫_ℂ) =ᵐ[volume]
        fun x => (f x * (bulkGaussian N x * pN N k x : ℝ)) / (s:ℂ) := by
      filter_upwards [(bulkHermiteValue_memLp N hN k).coeFn_toLp] with x hx
      change bulkHermiteVector N hN k x = bulkHermiteValue N k x at hx
      rw [hx]
      simp only [RCLike.inner_apply, bulkHermiteValue, Complex.conj_ofReal, Complex.ofReal_div]
      simp [s, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have hz := ho k
    rw [L2.inner_def, integral_congr_ae hpt, integral_div] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hne
  have hh := bulk_actual_complex_hermite_complete N hN f (Lp.memLp f) hm
  rw [Submodule.mem_bot]
  apply Lp.ext
  exact hh.trans (Lp.coeFn_zero ℂ 2 volume).symm

noncomputable def bulkHermiteBasis (N : ℝ) (hN : 0 < N) : HilbertBasis ℕ ℂ BulkL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (bulkHermiteVector_orthonormal N hN) (bulkHermiteVector_perp_zero N hN)

#print axioms bulkHermiteBasis

end GinibreWall
