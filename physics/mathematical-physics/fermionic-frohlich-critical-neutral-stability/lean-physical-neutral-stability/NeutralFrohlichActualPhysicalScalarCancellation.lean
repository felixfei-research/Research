import NeutralFrohlichActualCoulombConvolution

/-! Insert the proved physical Coulomb convolution into Eq. (4.2).
No distinct-pair integral premise remains. Unit-profile realization
and actual mixed product integrability remain explicit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_physical_coulomb_prefactor :
    (Real.pi*Real.sqrt Real.pi)⁻¹=Real.pi^(-(3/2):ℝ) := by
  rw [Real.rpow_neg Real.pi_pos.le,Real.sqrt_eq_rpow]
  congr 1
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one]

theorem actual_physical_scalar_cancellation (x : ι→PhysSpace) (hx : Function.Injective x)
    (L s : ι→PhysSpace→ℝ)
    (hLL : ∀ i j, Integrable (fun y=>L i y*L j y) volume)
    (hSL : ∀ i j, Integrable (fun y=>s i y*L j y) volume)
    (hv : ∀ i y,physicalCoulombField (x i) y=L i y+s i y)
    (hs : ∀ i j,i≠j→∀ y,s i y*s j y=0)
    (α : ℝ) :
    α*(∑ i,∑ j ∈ (Finset.univ.erase i),(dist (x i) (x j))⁻¹)-α*fieldScalar L s =
      -α*∑ i,selfFieldScalar L s i :=
  actual_scalar_neutral_remainder L s (physicalCoulombField ∘ x) hLL hSL hv hs x
    (fun i j hij=>(actual_physical_coulomb_convolution (x i) (x j) (fun he=>hij (hx he))).2) α

theorem actual_scaled_scalar_remainder_bound (x : ι→PhysSpace)
    (R : ι→ℝ) (hR : ∀ i,0<R i) (L s : PhysSpace→ℝ) (α : ℝ) (hα:0≤α) :
    |α*(∑ i,selfFieldScalar
      (fun j=>scaledShortProfile (R j) (((R j)⁻¹)^2) L (x j))
      (fun j=>scaledShortProfile (R j) (((R j)⁻¹)^2) s (x j)) i)|≤
      α * |(∫ y,(L y)^2)+2*(∫ y,s y*L y)| *(∑ i,(R i)⁻¹) := by
  let C := (∫ y,(L y)^2)+2*(∫ y,s y*L y)
  have he (i : ι) : selfFieldScalar
      (fun j=>scaledShortProfile (R j) (((R j)⁻¹)^2) L (x j))
      (fun j=>scaledShortProfile (R j) (((R j)⁻¹)^2) s (x j)) i=(R i)⁻¹*C :=
    scaled_self_field_scalar (R i) (hR i) L s (x i)
  simp_rw [he,←Finset.sum_mul,abs_mul,abs_of_nonneg hα,
    abs_of_nonneg (Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hR i).le)]
  change α*((∑ i,(R i)⁻¹) * |C|) ≤ α * |C| *(∑ i,(R i)⁻¹)
  exact le_of_eq (by ring)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_physical_coulomb_prefactor
#print axioms NeutralFrohlichGram.actual_physical_scalar_cancellation
#print axioms NeutralFrohlichGram.actual_scaled_scalar_remainder_bound
