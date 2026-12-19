import GinibreEdgeCriticalCutoff

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

def edgeSchwartzCoeff (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) : ℂ :=
  (edgePhysicalBasis n).repr (bulkSchwartzLp φ) j

def edgeForwardCoeff (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) : ℂ :=
  (bulkWeightDown (bulkN n) j : ℂ) * edgeSchwartzCoeff n φ (j+1)

def edgeBackwardCoeff (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) : ℂ :=
  match j with
  | 0 => 0
  | i+1 => (bulkWeightDown (bulkN n) i : ℂ) * edgeSchwartzCoeff n φ i

theorem edgeSchwartzCoeff_smul (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (c : ℝ) (j : ℕ) :
    edgeSchwartzCoeff n (c • φ) j = (c:ℂ) * edgeSchwartzCoeff n φ j := by
  have h : c • φ = (c:ℂ) • φ := by ext; simp [Complex.real_smul]
  unfold edgeSchwartzCoeff
  rw [h,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

theorem edgeSchwartzCoeff_add (n : ℕ) (φ ψ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    edgeSchwartzCoeff n (φ + ψ) j = edgeSchwartzCoeff n φ j + edgeSchwartzCoeff n ψ j := by
  unfold edgeSchwartzCoeff
  rw [map_add,map_add,lp.coeFn_add,Pi.add_apply]

theorem edgeSchwartzCoeff_neg (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    edgeSchwartzCoeff n (-φ) j = -edgeSchwartzCoeff n φ j := by
  unfold edgeSchwartzCoeff
  rw [map_neg,map_neg,lp.coeFn_neg,Pi.neg_apply]

theorem edgeSchwartzCoeff_scaledLower (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    ((edgeRatio n : ℝ):ℂ) * edgeSchwartzCoeff n (bulkLowerCore (edgeModelN n) (edgeCenter n) φ) j =
      edgeForwardCoeff n φ j := by
  unfold edgeSchwartzCoeff edgeForwardCoeff
  rw [edgePhysicalBasis_eq_old,bulkLowerCore_coeff,← mul_assoc,← Complex.ofReal_mul,edgeWeightDown_scaled]
  simp [edgeSchwartzCoeff,edgePhysicalBasis_eq_old]

theorem edgeSchwartzCoeff_scaledRaise (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    ((edgeRatio n : ℝ):ℂ) * edgeSchwartzCoeff n (bulkRaiseCore (edgeModelN n) (edgeCenter n) φ) j =
      edgeBackwardCoeff n φ j := by
  unfold edgeSchwartzCoeff edgeBackwardCoeff
  rw [edgePhysicalBasis_eq_old]
  cases j with
  | zero => rw [bulkRaiseCore_coeff_zero,mul_zero]
  | succ j =>
    rw [bulkRaiseCore_coeff_succ,← mul_assoc,← Complex.ofReal_mul,edgeWeightDown_scaled]
    simp [edgeSchwartzCoeff,edgePhysicalBasis_eq_old]

theorem edgeSchwartzCoeff_scaled_position (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    edgeSchwartzCoeff n (bulkWeightX φ) j =
      (edgeDen n:ℂ) *
        ((edgeForwardCoeff n φ j + edgeBackwardCoeff n φ j)/2 -
          (Real.sqrt 2:ℂ) * edgeSchwartzCoeff n φ j) := by
  have hlo := edgeSchwartzCoeff_scaledLower n φ j
  have hra := edgeSchwartzCoeff_scaledRaise n φ j
  unfold bulkLowerCore at hlo
  unfold bulkRaiseCore at hra
  simp only [edgeSchwartzCoeff_add,edgeSchwartzCoeff_smul,edgeSchwartzCoeff_neg] at hlo hra
  have hC : (edgeRatio n:ℂ)*(edgeCenter n:ℂ) = (Real.sqrt 2:ℂ) := by
    exact_mod_cast edgeRatio_center n
  have hw : (edgeRatio n:ℂ)*((edgeModelN n)⁻¹:ℝ) = ((edgeDen n)⁻¹:ℝ) := by
    exact_mod_cast edgeRatio_weight n
  have hd : (edgeDen n:ℂ) * ((edgeDen n)⁻¹:ℝ) = 1 := by
    exact_mod_cast (mul_inv_cancel₀ (edgeDen_pos n).ne')
  linear_combination ((edgeDen n:ℂ)/2)*(hlo+hra) -
    (edgeDen n:ℂ)*edgeSchwartzCoeff n φ j*hC -
    (edgeDen n:ℂ)*edgeSchwartzCoeff n (bulkWeightX φ) j*hw -
    edgeSchwartzCoeff n (bulkWeightX φ) j*hd

theorem edgeSchwartzCoeff_scaled_deriv (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    edgeForwardCoeff n φ j - edgeBackwardCoeff n φ j =
      (2:ℂ)*(edgeRatio n:ℂ)*edgeSchwartzCoeff n (bulkD φ) j := by
  have hlo := edgeSchwartzCoeff_scaledLower n φ j
  have hra := edgeSchwartzCoeff_scaledRaise n φ j
  unfold bulkLowerCore at hlo
  unfold bulkRaiseCore at hra
  simp only [edgeSchwartzCoeff_add,edgeSchwartzCoeff_smul,edgeSchwartzCoeff_neg] at hlo hra
  linear_combination -hlo+hra

#print axioms edgeSchwartzCoeff_scaled_position
#print axioms edgeSchwartzCoeff_scaled_deriv
end
end GinibreWall
