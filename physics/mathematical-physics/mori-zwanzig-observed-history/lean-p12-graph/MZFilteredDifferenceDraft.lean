import MZFilteredAccretiveDraft

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem filtered_difference_exact (G G' : M) (z : ℂ) (ρ : ℝ)
    (hρ : 0<ρ) (hG : G.det≠0) (hG' : G'.det≠0)
    (h : ∀ v : E, z.re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re)
    (h' : ∀ v : E, z.re*‖G'.toEuclideanLin v‖^2 ≤ (probe v G').re) :
    filteredMatrix G' z ρ - filteredMatrix G z ρ =
    (1-((ρ:ℂ)-z) • filteredMatrix G' z ρ) * (G'-G) *
      (1-((ρ:ℂ)-z) • filteredMatrix G z ρ) := by
  let A := shiftedInvMatrix G z ρ
  let B := shiftedInvMatrix G' z ρ
  let R := filteredMatrix G z ρ
  let S := filteredMatrix G' z ρ
  let c := ((ρ:ℂ)-z)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (shiftedInvMatrix_det_ne G z ρ hρ hG h)
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (shiftedInvMatrix_det_ne G' z ρ hρ hG' h')
  have hAR : A*R=1 := Matrix.mul_nonsing_inv _ hA
  have hSB : S*B=1 := Matrix.nonsing_inv_mul _ hB
  have hd : A-B=G⁻¹-(G')⁻¹ := by unfold A B shiftedInvMatrix; abel
  have hv1 : S*(G')⁻¹ = 1-c • S := by
    calc
      _ = S*B-S*(c • (1:M)) := by unfold B shiftedInvMatrix c; rw [mul_add]; abel
      _ = _ := by rw [hSB,Matrix.mul_smul,mul_one]
  have hv2 : G⁻¹*R = 1-c • R := by
    calc
      _ = A*R-(c • (1:M))*R := by unfold A shiftedInvMatrix c; rw [add_mul]; abel
      _ = _ := by rw [hAR,Matrix.smul_mul,one_mul]
  have hi1 : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)
  have hi2 : (G')⁻¹*G'=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG')
  have hmiddle : (G')⁻¹*(G'-G)*G⁻¹ = G⁻¹-(G')⁻¹ := by
    rw [mul_sub,sub_mul,hi2,one_mul,mul_assoc ((G')⁻¹) G,hi1,mul_one]
  change S-R=(1-c • S)*(G'-G)*(1-c • R)
  calc
    _ = S*(A-B)*R := by simp only [mul_sub,sub_mul,mul_assoc S A R,hAR,hSB,mul_one,one_mul]
    _ = S*(G⁻¹-(G')⁻¹)*R := by rw [hd]
    _ = _ := by rw [← hmiddle,← hv1,← hv2]; noncomm_ring

#print axioms filtered_difference_exact
end MZResidue
