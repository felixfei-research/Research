import NeutralFrohlichActualOneCenterHardy

/-! Connect the operator-norm energy used by the radial contraction to
the ordinary physical coordinate kinetic energy, with no dimensional
loss or additional T-domination assumption. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def physicalCoordinateKinetic (u : PhysSpace → E) (x : PhysSpace) : ℝ :=
  ∑ i, ‖fderiv ℝ u x (physBasis i)‖^2

theorem actual_operator_norm_sq_le_coordinate (D : PhysSpace →L[ℝ] E) :
    ‖D‖^2 ≤ ∑ i,‖D (physBasis i)‖^2 := by
  let S := ∑ i,‖D (physBasis i)‖^2
  have hS : 0≤S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hop : ‖D‖ ≤ Real.sqrt S := by
    apply D.opNorm_le_bound (Real.sqrt_nonneg S)
    intro v
    have hTri : ‖D v‖ ≤ ∑ i,‖⟪physBasis i,v⟫‖ * ‖D (physBasis i)‖ := by
      conv_lhs => rw [←physBasis.sum_repr' v,map_sum]
      simp only [map_smul]
      simpa only [norm_smul] using norm_sum_le (Finset.univ : Finset (Fin 3))
        (fun i => ⟪physBasis i,v⟫ • D (physBasis i))
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i => ‖⟪physBasis i,v⟫‖) (fun i => ‖D (physBasis i)‖)
    rw [physBasis.sum_sq_norm_inner_right] at hc
    change (∑ i,‖⟪physBasis i,v⟫‖ * ‖D (physBasis i)‖)^2 ≤ ‖v‖^2*S at hc
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hS]
    simpa only [mul_comm] using hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hS)

theorem actual_coordinate_kinetic_integrable (u : PhysSpace→E) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : Integrable (physicalCoordinateKinetic u) volume := by
  unfold physicalCoordinateKinetic
  apply integrable_finset_sum _ _
  intro i hi
  exact (((contDiff_one_iff_fderiv.mp hu).2.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
    (((hc.fderiv_apply ℝ (physBasis i)).norm).comp_left (g := fun y : ℝ => y^2) (by norm_num))

theorem actual_integrated_kinetic_domination (u : PhysSpace→E) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    (∫ x,physicalKineticDensity u x) ≤ ∫ x,physicalCoordinateKinetic u x :=
  integral_mono (physical_kinetic_integrable u hu hc) (actual_coordinate_kinetic_integrable u hu hc)
    (fun x => actual_operator_norm_sq_le_coordinate (fderiv ℝ u x))

/-- The physical compact smooth conditional fiber from the sole
usual spin-sensitive LT estimate, with literal kinetic and the
actual nearest-anchor and density integrals. -/
theorem physical_conditional_probe_from_actual_kinetic_LT {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace→E)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (K q b : ℝ)
    (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,physicalMassDensity u x^(5/3:ℝ)) ≤ ∫ x,physicalCoordinateKinetic u x) :
    b*(∫ x,nearestAnchorWeight a x*physicalMassDensity u x) -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*
       (∑ i,(nearestSeparation a i)⁻¹^2) ≤ ∫ x,physicalCoordinateKinetic u x :=
  physical_conditional_probe_from_LT a ha u hu hc K q b _ hK hq hb hbSmall
    (actual_integrated_kinetic_domination u hu hc) hLT
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_operator_norm_sq_le_coordinate
#print axioms NeutralFrohlichGram.actual_coordinate_kinetic_integrable
#print axioms NeutralFrohlichGram.actual_integrated_kinetic_domination
#print axioms NeutralFrohlichGram.physical_conditional_probe_from_actual_kinetic_LT
