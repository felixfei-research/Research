import IwaniecActualPrimitiveExterior

/-! Original §3: the closed convex cap constraint is genuinely
nonempty, and the Hilbert minimizer produces the very radius-bounded
weak exterior field. The concrete contact/angle and derived periodic
div–curl identity give all L² fields required in the envelope proof. -/
set_option maxHeartbeats 2800000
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

theorem actual_periodic_constrained_projection_fields
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (φ ψ : ActualTorusC1Test d U) (R : ℝ) (hR : 0<R) :
    let X := torusContinuousL2 (actualExteriorContinuous B φ)
    let Y := torusContinuousL2 (actualExteriorContinuous (fun j=>(B j).adjoint) ψ)
    ∃ z : H2 μ U, z∈pointRadius μ R ∧
      (∀ᵐ q ∂μ,‖z q‖<R→(X-z) q=0) ∧
      0≤⟪z,X-z⟫ ∧ ⟪z,Y⟫=0 := by
  let A : d→U→L[ℝ]U := fun j=>(B j).adjoint
  let η := weakGaugePi μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)
  let X := torusContinuousL2 (actualExteriorContinuous B φ)
  let Y := torusContinuousL2 (actualExteriorContinuous A ψ)
  have hzero : actualConstantL2 («d»:=d) (0:U)=0 := by unfold actualConstantL2; simp
  have ha : actualConstantL2 («d»:=d) (0:U)∈pointRadius μ R := by
    rw [hzero]
    filter_upwards [Lp.coeFn_zero U 2 μ] with q hq
    change ‖(0:H2 μ U) q‖≤R
    rw [hq,Pi.zero_apply,norm_zero]
    exact hR.le
  obtain ⟨ζ,hζ,hmin,_⟩ := literal_weak_constraint_minimizer μ (actualWeakTestAdjoint A)
    actualWeakTestValue (actualConstantL2 (0:U)) R hR.le ha η
  obtain ⟨hGauge,z,hz,hZ⟩ := hζ
  have hC : ζ∈actualPeriodicConstraint A (0:U) R := ⟨hGauge,z,hz,hZ⟩
  obtain ⟨Dh,Dζ,hh,hζL,hzEq,hContact,hAngle⟩ :=
    literal_periodic_contact_and_angle_concrete B 0 R hR hCAR hExterior φ ζ z hC hz hZ hmin
  rw [hzero,zero_add] at hzEq
  let Dη (j : d) := Dh j + Dζ j
  have hDη (j : d) : Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k))
    (actualMollifierStep k) η) atTop (𝓝 (Dη j)) := by
    have h := (hh j).add (hζL j)
    convert h using 1
    funext k
    rw [←map_add,sub_add_cancel]
  have hX := actual_projected_exterior_strong_representation B φ Dη hDη
  have hDiff : X-z=∑ j,actualL2Coefficient (B j) (Dh j) := by
    change torusContinuousL2 (actualExteriorContinuous B φ)-z=_
    rw [hX,hzEq]
    simp only [Dη,map_add,Finset.sum_add_distrib,add_sub_cancel_right]
  obtain ⟨Dψ,hDψ⟩ := actual_smooth_primitive_derivatives ψ
  have hY := actual_smooth_exterior_strong_representation A ψ Dψ hDψ
  have hPair : ⟪z,Y⟫=0 := by
    change ⟪z,torusContinuousL2 (actualExteriorContinuous A ψ)⟫=0
    rw [hzEq,hY]
    exact actual_periodic_div_curl_from_centered_limits B hExterior
      (fun k j=>actualCoordinateShift j (actualMollifierStep k)) actualMollifierStep ζ (actualWeakTestValue ψ)
      Dζ Dψ hζL hDψ
  change ∃ z : H2 μ U, z∈pointRadius μ R ∧
      (∀ᵐ q ∂μ,‖z q‖<R→(X-z) q=0) ∧ 0≤⟪z,X-z⟫ ∧ ⟪z,Y⟫=0
  exact ⟨z,hz,by simpa only [hDiff] using hContact,by simpa only [hDiff] using hAngle,hPair⟩

#print axioms IwaniecMartin.actual_periodic_constrained_projection_fields
end IwaniecMartin
