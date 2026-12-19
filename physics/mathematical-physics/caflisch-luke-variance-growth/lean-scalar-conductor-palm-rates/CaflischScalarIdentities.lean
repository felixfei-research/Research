import CaflischScalarConditional
open Set Finset Filter MeasureTheory
open scoped BigOperators
namespace CaflischScalar
variable {ι Ψ : Type*} [MeasurableSpace Ψ]

noncomputable def branchInfluence {ν : Measure Ψ} {p : ℝ}
    (L : ConditionalMarkLaw ν p ι) (Y : Ψ→ℝ) (j : ι) (z : Ψ) :=
  if L.bit j z then Y (L.setBit j false z)-Y z else 0

theorem actual_presence_difference {ν : Measure Ψ} {p : ℝ}
    (L : ConditionalMarkLaw ν p ι) (Y : Ψ→ℝ) (j : ι)
    (hI : Integrable (branchInfluence L Y j) ν)
    (h0 : Integrable (fun z=>Y (L.setBit j false z)) ν)
    (h1 : Integrable (fun z=>Y (L.setBit j true z)) ν) :
    (∫ z,branchInfluence L Y j z ∂ν) = p*BranchDifference ν L Y j := by
  rw [L.split j (branchInfluence L Y j) hI]
  simp only [branchInfluence,L.own,L.overwrite, Bool.false_eq_true,if_false,if_true,integral_zero,
    mul_zero,zero_add,bern,BranchDifference]
  rw [integral_sub h0 h1]

theorem actual_removal_odds {ν : Measure Ψ} {p : ℝ} (hp : p<1)
    (L : ConditionalMarkLaw ν p ι) (Z : Ψ→ℝ) (j : ι)
    (hT : Integrable (fun z=>if L.bit j z then Z (L.setBit j false z) else 0) ν)
    (hF : Integrable (fun z=>if L.bit j z then 0 else Z z) ν) :
    (∫ z, (if L.bit j z then Z (L.setBit j false z) else 0) ∂ν) =
      (p/(1-p))*(∫ z, (if L.bit j z then 0 else Z z) ∂ν) := by
  rw [L.split j _ hT,L.split j _ hF]
  simp only [L.own,L.overwrite,Bool.false_eq_true,if_false,if_true,integral_zero,mul_zero,
    zero_add,add_zero]
  exact absence_presence_redraw hp

end CaflischScalar
