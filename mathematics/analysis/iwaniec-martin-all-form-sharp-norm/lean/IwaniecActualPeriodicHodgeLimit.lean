import IwaniecActualCenteredPeriodicHodge

/-! The genuine bounded centered differences imply the periodic Hodge
identity at their actual strong L² limits. For a coclosed pair the
coderivative term is zero; the constant pairs to zero by true shift
invariance. This discharges the Hodge identity and constant-pairing
interfaces in (2.3), relative to the first-order limit and coefficient
Clifford/coclosed identities. -/
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem actual_centered_variational_angle (A : d→U→L[ℝ]U) (a : U) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (y : ActualTorus d) (t : ℝ) :
    0≤⟪actualCenteredDifference y t (η-ζ),actualCenteredDifference y t ζ⟫ := by
  simp only [actualCenteredDifference_apply,real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  apply mul_nonneg (mul_self_nonneg _)
  have h := literal_periodic_translation_angle A a R η ζ hζ hmin (y+y)
  have he (v : H2 μ U) : actualTorusShift y (actualTorusShift y v-actualTorusShift (-y) v)=
      actualTorusShift (y+y) v-v := by
    rw [map_sub,actualTorusShift_add,actualTorusShift_add,add_neg_cancel,actualTorusShift_zero]
  rw [←(actualTorusShift (E:=U) y).inner_map_map,he,he]
  exact h

theorem actual_centered_difference_fixed_pairing (y : ActualTorus d) (t : ℝ)
    (a v : H2 μ U) (h1 : actualTorusShift y a=a) (h2 : actualTorusShift (-y) a=a) :
    ⟪a,actualCenteredDifference y t v⟫=0 := by
  rw [actualCenteredDifference_apply,real_inner_smul_right,inner_sub_right,
    actualTorusShift_inner,actualTorusShift_inner,neg_neg,h1,h2,sub_self,mul_zero]

theorem actual_centered_constant_coefficient_pairing (B : U→L[ℝ]U) (a : U)
    (y : ActualTorus d) (t : ℝ) (v : H2 μ U) :
    ⟪actualConstantL2 a,actualL2Coefficient B (actualCenteredDifference y t v)⟫=0 := by
  rw [real_inner_comm,actualL2Coefficient_adj,real_inner_comm]
  apply actual_centered_difference_fixed_pairing
  · rw [actualL2Coefficient_shift,actualConstantL2_shift]
  · rw [actualL2Coefficient_shift,actualConstantL2_shift]

theorem actual_periodic_Hodge_identity_from_centered_limits (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (y : ℕ→d→ActualTorus d) (ts : ℕ→ℝ) (u v : H2 μ U)
    (Du Dv : d→H2 μ U)
    (hu : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) u) atTop (𝓝 (Du j)))
    (hv : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) v) atTop (𝓝 (Dv j))) :
    ⟪∑ i,actualL2Coefficient (B i) (Du i),∑ i,actualL2Coefficient (B i) (Dv i)⟫+
      ⟪∑ i,actualL2Coefficient (B i).adjoint (Du i),∑ i,actualL2Coefficient (B i).adjoint (Dv i)⟫=
      ∑ i,⟪Du i,Dv i⟫ := by
  let D (k : ℕ) (j : d) : H2 μ U→L[ℝ]H2 μ U := actualCenteredDifference (y k j) (ts k)
  let M (j : d) := actualL2Coefficient (d:=d) (B j)
  let C (j : d) := actualL2Coefficient (d:=d) (B j).adjoint
  have hDu : ∀ j,Tendsto (fun k=>D k j u) atTop (𝓝 (Du j)) := hu
  have hDv : ∀ j,Tendsto (fun k=>D k j v) atTop (𝓝 (Dv j)) := hv
  have hLu : Tendsto (fun k=>∑ j,M j (D k j u)) atTop (𝓝 (∑ j,M j (Du j))) :=
    tendsto_finset_sum _ (fun j _=>((M j).continuous.tendsto (Du j)).comp (hDu j))
  have hLv : Tendsto (fun k=>∑ j,M j (D k j v)) atTop (𝓝 (∑ j,M j (Dv j))) :=
    tendsto_finset_sum _ (fun j _=>((M j).continuous.tendsto (Dv j)).comp (hDv j))
  have hCu : Tendsto (fun k=>∑ j,C j (D k j u)) atTop (𝓝 (∑ j,C j (Du j))) :=
    tendsto_finset_sum _ (fun j _=>((C j).continuous.tendsto (Du j)).comp (hDu j))
  have hCv : Tendsto (fun k=>∑ j,C j (D k j v)) atTop (𝓝 (∑ j,C j (Dv j))) :=
    tendsto_finset_sum _ (fun j _=>((C j).continuous.tendsto (Dv j)).comp (hDv j))
  have hL : Tendsto (fun k=>⟪∑ j,M j (D k j u),∑ j,M j (D k j v)⟫+
      ⟪∑ j,C j (D k j u),∑ j,C j (D k j v)⟫) atTop
      (𝓝 (⟪∑ j,M j (Du j),∑ j,M j (Dv j)⟫+⟪∑ j,C j (Du j),∑ j,C j (Dv j)⟫)) :=
    (hLu.inner hLv).add (hCu.inner hCv)
  have hRight : Tendsto (fun k=>∑ j,⟪D k j u,D k j v⟫) atTop (𝓝 (∑ j,⟪Du j,Dv j⟫)) :=
    tendsto_finset_sum _ (fun j _=>(hDu j).inner (hDv j))
  apply tendsto_nhds_unique hL
  apply hRight.congr'
  filter_upwards [] with k
  exact (actual_centered_periodic_Hodge_identity B hB (y k) (ts k) u v).symm

theorem literal_periodic_centered_exterior_angle (B : d→U→L[ℝ]U) (a : U) (R : ℝ)
    (hB : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (y : ℕ→d→ActualTorus d) (ts : ℕ→ℝ) (Dh Dζ : d→H2 μ U)
    (hh : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) (η-ζ)) atTop (𝓝 (Dh j)))
    (hζL : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) ζ) atTop (𝓝 (Dζ j)))
    (hδh : (∑ i,actualL2Coefficient (B i).adjoint (Dh i))=0)
    (hδζ : (∑ i,actualL2Coefficient (B i).adjoint (Dζ i))=0)
    (z : H2 μ U) (hZ : z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Dζ i)) :
    0≤⟪z,∑ i,actualL2Coefficient (B i) (Dh i)⟫ := by
  have hAng (j : d) : 0≤⟪Dh j,Dζ j⟫ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((hh j).inner (hζL j))
      (Eventually.of_forall (fun k=>actual_centered_variational_angle (fun j=>(B j).adjoint) a R η ζ hζ hmin (y k j) (ts k)))
  have hsum : 0≤∑ j,⟪Dh j,Dζ j⟫ := Finset.sum_nonneg (fun j _=>hAng j)
  have hH := actual_periodic_Hodge_identity_from_centered_limits B hB y ts (η-ζ) ζ Dh Dζ hh hζL
  rw [hδh,hδζ,inner_zero_left,add_zero] at hH
  rw [←hH] at hsum
  have hMean (i : d) : ⟪actualConstantL2 a,actualL2Coefficient (B i) (Dh i)⟫=0 := by
    have hLim := (((innerSL ℝ (actualConstantL2 (d:=d) a)).continuous.comp
      (actualL2Coefficient (d:=d) (B i)).continuous).tendsto (Dh i)).comp (hh i)
    have hz (k : ℕ) : ⟪actualConstantL2 a,actualL2Coefficient (B i)
      (actualCenteredDifference (y k i) (ts k) (η-ζ))⟫=0 :=
      actual_centered_constant_coefficient_pairing (B i) a (y k i) (ts k) (η-ζ)
    have hzLim : Tendsto (fun k=>⟪actualConstantL2 a,actualL2Coefficient (B i)
      (actualCenteredDifference (y k i) (ts k) (η-ζ))⟫) atTop (𝓝 0) := by
      rw [show (fun k=>⟪actualConstantL2 a,actualL2Coefficient (B i)
        (actualCenteredDifference (y k i) (ts k) (η-ζ))⟫)=(fun _ : ℕ=>(0:ℝ)) from funext hz]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hLim hzLim
  rw [hZ,inner_add_left,inner_sum]
  simp only [hMean,Finset.sum_const_zero,zero_add,real_inner_comm (∑ i,actualL2Coefficient (B i) (Dh i))]
  exact hsum

#print axioms IwaniecMartin.actual_centered_variational_angle
#print axioms IwaniecMartin.actual_centered_difference_fixed_pairing
#print axioms IwaniecMartin.actual_centered_constant_coefficient_pairing
#print axioms IwaniecMartin.actual_periodic_Hodge_identity_from_centered_limits
#print axioms IwaniecMartin.literal_periodic_centered_exterior_angle
end IwaniecMartin

