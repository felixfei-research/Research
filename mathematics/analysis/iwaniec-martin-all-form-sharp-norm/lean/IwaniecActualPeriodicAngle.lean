import IwaniecActualPeriodicContactAE

/-! Exact angle step (2.3) from the genuine periodic minimizer. Both
signed translates are tested in the variational inequality; the
first-order L² limits, periodic Hodge identity and vanishing constant
derivative pairing are exposed as physical Sobolev interfaces. -/
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem literal_periodic_translation_angle (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (y : ActualTorus d) :
    0≤⟪actualTorusShift y (η-ζ)-(η-ζ),actualTorusShift y ζ-ζ⟫ := by
  have hC : Convex ℝ (actualPeriodicConstraint (d:=d) A a R) := literal_convex_weak_constraint μ _ _ _ _
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hC hζ).mp hmin
  have hp := hvar _ (actualPeriodicConstraint_shift A a R y ζ hζ)
  have hm := hvar _ (actualPeriodicConstraint_shift A a R (-y) ζ hζ)
  have he := actual_periodic_symmetric_deficit_pointwise y (η-ζ) ζ
  rw [show actualTorusShift y (η-ζ)-(η-ζ)= -((η-ζ)-actualTorusShift y (η-ζ)) by abel,
      show actualTorusShift y ζ-ζ= -(ζ-actualTorusShift y ζ) by abel,inner_neg_left,inner_neg_right,neg_neg,←he]
  rw [show ζ-actualTorusShift y ζ= -(actualTorusShift y ζ-ζ) by abel,
      show ζ-actualTorusShift (-y) ζ= -(actualTorusShift (-y) ζ-ζ) by abel,inner_neg_right,inner_neg_right]
  linarith only [hp,hm]

def actualCoordinateDifferenceQuotient (j : d) (t : ℝ) (v : H2 μ U) : H2 μ U :=
  t⁻¹ • (actualTorusShift (actualTorusFold (t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))) v-v)

theorem literal_periodic_difference_quotient_angle (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (j : d) (t : ℝ) :
    0≤⟪actualCoordinateDifferenceQuotient j t (η-ζ),actualCoordinateDifferenceQuotient j t ζ⟫ := by
  unfold actualCoordinateDifferenceQuotient
  rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (literal_periodic_translation_angle A a R η ζ hζ hmin _)

theorem literal_periodic_sobolev_angle_from_actual_limits (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (Dh Dζ : d→H2 μ U)
    (hDh : ∀ j,Tendsto (fun k=>actualCoordinateDifferenceQuotient j (ts k) (η-ζ)) atTop (𝓝 (Dh j)))
    (hDζ : ∀ j,Tendsto (fun k=>actualCoordinateDifferenceQuotient j (ts k) ζ) atTop (𝓝 (Dζ j))) :
    0≤∑ j,⟪Dh j,Dζ j⟫ := by
  apply Finset.sum_nonneg
  intro j _
  have hl : Tendsto (fun k : ℕ=>⟪actualCoordinateDifferenceQuotient j (ts k) (η-ζ),actualCoordinateDifferenceQuotient j (ts k) ζ⟫) atTop (𝓝 ⟪Dh j,Dζ j⟫) := (hDh j).inner (hDζ j)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall (fun k=>literal_periodic_difference_quotient_angle A a R η ζ hζ hmin j (ts k)))

theorem literal_periodic_exterior_angle_from_Hodge_identity (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (Dh Dζ : d→H2 μ U)
    (hDh : ∀ j,Tendsto (fun k=>actualCoordinateDifferenceQuotient j (ts k) (η-ζ)) atTop (𝓝 (Dh j)))
    (hDζ : ∀ j,Tendsto (fun k=>actualCoordinateDifferenceQuotient j (ts k) ζ) atTop (𝓝 (Dζ j)))
    (dh dζ z : H2 μ E)
    (hZ : z=actualConstantL2 a+dζ)
    (hHodge : (∑ j,⟪Dh j,Dζ j⟫)=⟪dh,dζ⟫)
    (hMean : ⟪actualConstantL2 a,dh⟫=0) : 0≤⟪z,dh⟫ := by
  have h := literal_periodic_sobolev_angle_from_actual_limits A a R η ζ hζ hmin ts Dh Dζ hDh hDζ
  rw [hHodge] at h
  rw [hZ,inner_add_left,hMean,zero_add,real_inner_comm]
  exact h

#print axioms IwaniecMartin.literal_periodic_translation_angle
#print axioms IwaniecMartin.literal_periodic_difference_quotient_angle
#print axioms IwaniecMartin.literal_periodic_sobolev_angle_from_actual_limits
#print axioms IwaniecMartin.literal_periodic_exterior_angle_from_Hodge_identity
end IwaniecMartin

