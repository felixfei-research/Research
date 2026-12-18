import MZFilteredP12CausalDraft
import MZFilteredPrimitiveLaplaceDraft

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem matrix_action_comp (A B : M) (u : E) :
    (A*B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  apply WithLp.ofLp_injective
  simp only [Matrix.ofLp_toEuclideanLin_apply,Matrix.mulVec_mulVec]

@[simp] theorem matrix_action_one (u : E) : (1:M).toEuclideanLin u=u := by
  apply WithLp.ofLp_injective
  simp only [Matrix.ofLp_toEuclideanLin_apply,Matrix.one_mulVec]

theorem filtered_of_line_equation (G : M) (z : ℂ) (ρ : ℝ) (hρ : 0<ρ)
    (hG : G.det≠0)
    (hs : ∀ v : E, z.re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re)
    (f r : E) (h : r=G.toEuclideanLin (f+(z-(ρ:ℂ)) • r)) :
    r=(filteredMatrix G z ρ).toEuclideanLin f := by
  have hg : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have h₁ : (G⁻¹).toEuclideanLin r=f+(z-(ρ:ℂ)) • r := by
    calc
      _ = (G⁻¹).toEuclideanLin (G.toEuclideanLin (f+(z-(ρ:ℂ)) • r)) :=
        congrArg (fun v => (G⁻¹).toEuclideanLin v) h
      _ = _ := by rw [← matrix_action_comp,Matrix.nonsing_inv_mul _ hg,matrix_action_one]
  let A := shiftedInvMatrix G z ρ
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (shiftedInvMatrix_det_ne G z ρ hρ hG hs)
  have h₂ : A.toEuclideanLin r=f := by
    change (G⁻¹+((ρ:ℂ)-z) • (1:M)).toEuclideanLin r=f
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,matrix_action_one,h₁,add_assoc,
      ← add_smul]
    simp
  change r=(A⁻¹).toEuclideanLin f
  rw [← h₂,←matrix_action_comp,Matrix.nonsing_inv_mul _ ha,matrix_action_one]

#print axioms filtered_of_line_equation
end MZResidue
