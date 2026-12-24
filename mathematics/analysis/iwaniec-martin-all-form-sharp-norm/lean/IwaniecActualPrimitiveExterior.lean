import IwaniecActualConcreteContact
import IwaniecActualCenteredDivCurl

/-! The original smooth periodic primitive is connected to its
constrained Hilbert projection and actual exterior field. The weak
exterior representation is derived by literal periodic integration by
parts and the gauge identity, not imposed as a separate premise. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]

theorem actual_smooth_primitive_derivatives (φ : ActualTorusC1Test d U) :
    ∃ Dφ : d→H2 μ U,∀ j,Tendsto (fun k=>actualCenteredDifference
      (actualCoordinateShift j (actualMollifierStep k)) (actualMollifierStep k) (actualWeakTestValue φ))
      atTop (𝓝 (Dφ j)) := by
  have h (j : d) (k : ℕ) : ‖actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k))
      (actualMollifierStep k) (actualWeakTestValue φ)‖≤‖φ.jet j‖ :=
    actual_centered_bound_of_two_shifts _ j _ _ (actualMollifierStep_pos k).ne' (norm_nonneg _)
      (actual_periodic_test_coordinate_L2_bound φ j _) (by simpa using actual_periodic_test_coordinate_L2_bound φ j (-actualMollifierStep k))
  choose Dφ hDφ using fun j=>actual_real_centered_derivative_exists (actualWeakTestValue φ) j actualMollifierStep
    actualMollifierStep_to_zero (fun k=>(actualMollifierStep_pos k).ne') (‖φ.jet j‖) (h j)
  exact ⟨Dφ,hDφ⟩

theorem actual_smooth_exterior_strong_representation (B : d→U→L[ℝ]U)
    (φ : ActualTorusC1Test d U) (Dφ : d→H2 μ U)
    (hDφ : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k))
      (actualMollifierStep k) (actualWeakTestValue φ)) atTop (𝓝 (Dφ j))) :
    torusContinuousL2 (actualExteriorContinuous B φ)=∑ j,actualL2Coefficient (B j) (Dφ j) := by
  have hW (ψ : ActualTorusC1Test d U) :
      ⟪actualWeakTestValue ψ,torusContinuousL2 (actualExteriorContinuous B φ)⟫=
      ⟪actualWeakTestValue ψ,actualConstantL2 (0:U)⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) ψ,actualWeakTestValue φ⟫ := by
    rw [show actualConstantL2 («d»:=d) (0:U)=0 by unfold actualConstantL2; simp,inner_zero_right,zero_add]
    exact actual_periodic_exterior_pairing B φ ψ
  have h := actual_periodic_weak_exterior_from_centered B 0 (actualWeakTestValue φ)
    (torusContinuousL2 (actualExteriorContinuous B φ)) Dφ actualMollifierStep actualMollifierStep_to_zero
    (fun k=>(actualMollifierStep_pos k).ne') hDφ hW
  simpa [actualConstantL2] using h

theorem actual_projected_exterior_strong_representation (B : d→U→L[ℝ]U)
    (φ : ActualTorusC1Test d U) (Dη : d→H2 μ U)
    (hDη : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k))
      (actualMollifierStep k) (weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) (actualWeakTestValue φ)))
        atTop (𝓝 (Dη j))) :
      torusContinuousL2 (actualExteriorContinuous B φ)=∑ j,actualL2Coefficient (B j) (Dη j) := by
  let A := fun j=>(B j).adjoint
  let η := weakGaugePi μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)
  have hEq := congrFun (literal_dPi_equals_d μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)) 
  have hW (ψ : ActualTorusC1Test d U) :
      ⟪actualWeakTestValue ψ,torusContinuousL2 (actualExteriorContinuous B φ)⟫=
      ⟪actualWeakTestValue ψ,actualConstantL2 (0:U)⟫+
        ⟪actualWeakTestAdjoint A ψ,η⟫ := by
    rw [show actualConstantL2 («d»:=d) (0:U)=0 by unfold actualConstantL2; simp,inner_zero_right,zero_add]
    rw [actual_periodic_exterior_pairing B φ ψ]
    exact (hEq ψ).symm
  have h := actual_periodic_weak_exterior_from_centered B 0 η
    (torusContinuousL2 (actualExteriorContinuous B φ)) Dη actualMollifierStep actualMollifierStep_to_zero
    (fun k=>(actualMollifierStep_pos k).ne') hDη hW
  simpa [actualConstantL2] using h

theorem actual_periodic_primitive_divcurl (B : d→U→L[ℝ]U)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (φ ψ : ActualTorusC1Test d U) :
    ⟪torusContinuousL2 (actualExteriorContinuous B φ),
      torusContinuousL2 (actualExteriorContinuous (fun j=>(B j).adjoint) ψ)⟫=0 := by
  obtain ⟨Dφ,hDφ⟩ := actual_smooth_primitive_derivatives φ
  obtain ⟨Dψ,hDψ⟩ := actual_smooth_primitive_derivatives ψ
  rw [actual_smooth_exterior_strong_representation B φ Dφ hDφ,
    actual_smooth_exterior_strong_representation (fun j=>(B j).adjoint) ψ Dψ hDψ]
  exact actual_periodic_div_curl_from_centered_limits B hExterior (fun k j=>actualCoordinateShift j (actualMollifierStep k))
    actualMollifierStep (actualWeakTestValue φ) (actualWeakTestValue ψ) Dφ Dψ hDφ hDψ

theorem actual_periodic_exterior_zero_mean (B : d→U→L[ℝ]U) (φ : ActualTorusC1Test d U) :
    (∫ q,actualExteriorContinuous B φ q ∂μ)=0 := by
  obtain ⟨Dφ,hDφ⟩ := actual_smooth_primitive_derivatives φ
  let a : U := ∫ q,actualExteriorContinuous B φ q ∂μ
  have h := actual_exterior_limit_constant_pairing B a (fun k j=>actualCoordinateShift j (actualMollifierStep k))
    actualMollifierStep (actualWeakTestValue φ) Dφ hDφ
  rw [←actual_smooth_exterior_strong_representation B φ Dφ hDφ,actualConstantL2,actualContinuousL2_inner] at h
  change (∫ q,⟪a,actualExteriorContinuous B φ q⟫ ∂μ)=0 at h
  have hi : Integrable (actualExteriorContinuous B φ) μ :=
    (actualExteriorContinuous B φ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := (innerSL ℝ a).integral_comp_comm hi
  change (∫ q,⟪a,actualExteriorContinuous B φ q⟫ ∂μ)=⟪a,a⟫ at he
  rw [h] at he
  exact inner_self_eq_zero.mp he.symm

#print axioms IwaniecMartin.actual_smooth_primitive_derivatives
#print axioms IwaniecMartin.actual_smooth_exterior_strong_representation
#print axioms IwaniecMartin.actual_projected_exterior_strong_representation
#print axioms IwaniecMartin.actual_periodic_primitive_divcurl
#print axioms IwaniecMartin.actual_periodic_exterior_zero_mean
end IwaniecMartin
