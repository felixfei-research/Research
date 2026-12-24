import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

noncomputable section
open scoped InnerProduct
namespace LaughlinSlowField
open ContinuousLinearMap

variable {E F V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The exact Gram kernel identity for the abstract wedge column map. -/
theorem actual_gram_kernel (W : E →L[ℂ] F) :
    LinearMap.ker (W† ∘L W) = LinearMap.ker W := by
  ext x
  simp only [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]
  constructor
  · intro h
    have hs := W.apply_norm_sq_eq_inner_adjoint_left x
    have hzero : ‖W x‖^2=0 := by simpa [ContinuousLinearMap.comp_apply,h] using hs
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (W x)])
  · intro h; simp [h]

/-- The finite-dimensional range of W† is exactly the range of the
actual planar wedge Gram matrix W†W. No linear independence assumed. -/
theorem actual_gram_range (W : E →L[ℂ] F) :
    LinearMap.range (W† ∘L W) = LinearMap.range (W†) := by
  let G := W† ∘L W
  have hGadj : G†=G := by simp [G]
  have hGker : LinearMap.ker G=LinearMap.ker W := actual_gram_kernel W
  have h1 := G.orthogonal_ker
  have h2 := W.orthogonal_ker
  rw [hGadj,hGker] at h1
  have hGclosed : IsClosed (LinearMap.range G : Set E) := Submodule.closed_of_finiteDimensional _
  have hWclosed : IsClosed (LinearMap.range (W†) : Set E) := Submodule.closed_of_finiteDimensional _
  rw [hGclosed.submodule_topologicalClosure_eq] at h1
  rw [hWclosed.submodule_topologicalClosure_eq] at h2
  exact h1.symm.trans h2

/-- Gao's exact zero-allowance comparison G(2χ−E_D)G≥0 transports to
the wedge columns even when their Gram matrix is singular. Here B is the
actual coefficient difference 2χ−E_D. -/
theorem actual_zero_allowance_wedge_compression (W : E →L[ℂ] F) (B : E →L[ℂ] E)
    (hcert : ∀ x, 0≤(inner ℂ ((W† ∘L W) (B ((W† ∘L W) x))) x).re) :
    ∀ y, 0≤(inner ℂ (W (B ((W†) y))) y).re := by
  intro y
  let G := W† ∘L W
  have hGadj : G†=G := by simp [G]
  have hr : (W†) y ∈ LinearMap.range G := by
    rw [actual_gram_range W]
    exact LinearMap.mem_range_self _ y
  obtain ⟨x,hx⟩ := hr
  have hx' : G x=(W†) y := hx
  have hh := hcert x
  change 0≤(inner ℂ (G (B (G x))) x).re at hh
  have he : inner ℂ (G (B (G x))) x=inner ℂ (B (G x)) (G x) := by
    nth_rw 1 [← hGadj]
    exact G.adjoint_inner_left x (B (G x))
  rw [he,hx'] at hh
  have he' : inner ℂ (W (B ((W†) y))) y=inner ℂ (B ((W†) y)) ((W†) y) := by
    exact (W.adjoint_inner_right (B ((W†) y)) y).symm
  rw [he']
  exact hh

/-- Actual exterior pushforward of the planar wedge order by an arbitrary
linear map of abstract jets into physical jets, with no isometry or Gram
preservation assumption. This is the decisive order-transport step. -/
theorem actual_physical_jet_congruence (W : E →L[ℂ] F) (T : F →L[ℂ] V)
    (B : E →L[ℂ] E)
    (hcert : ∀ x, 0≤(inner ℂ ((W† ∘L W) (B ((W† ∘L W) x))) x).re) :
    ∀ v, 0≤(inner ℂ ((T ∘L W) (B (((T ∘L W)†) v))) v).re := by
  intro v
  have hh := actual_zero_allowance_wedge_compression W B hcert ((T†) v)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rw [← T.adjoint_inner_right]
  exact hh

/-- Exact decimal constant at the end of the transported certificate. -/
theorem actual_laughlin_constant :
    (1:ℝ)-92144309976470869849/10^20-61/4096=6366432211029130151/10^20 ∧
    1/20 < (6366432211029130151/10^20:ℝ) := by norm_num

#print axioms LaughlinSlowField.actual_gram_kernel
#print axioms LaughlinSlowField.actual_gram_range
#print axioms LaughlinSlowField.actual_zero_allowance_wedge_compression
#print axioms LaughlinSlowField.actual_physical_jet_congruence
#print axioms LaughlinSlowField.actual_laughlin_constant
end LaughlinSlowField
