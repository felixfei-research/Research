import IwaniecActualCenteredLocality
import IwaniecActualStrongAngleEndpoint
import IwaniecActualPeriodicContactAE

/-! The genuine strong centered locality now turns the actual residual
contact into actual exterior derivative contact (2.2). Together with
the preceding primitive's translation-bound derivative theorem it
gives both physical contact and angle for the same constrained
minimizer. The concrete localized even probability kernels and their
scaled jets remain analytic input conditions. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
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

theorem actual_exterior_contact_from_residual (B : d→U→L[ℝ]U)
    (R : ℝ) (h z : H2 μ U) (Dh : d→H2 μ U)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0))
    (hD : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) h)
      atTop (𝓝 (Dh j)))
    (hSlack : ∀ᵐ q ∂μ,‖z q‖<R→h q=0) :
    ∀ᵐ q ∂μ,‖z q‖<R→(∑ j,actualL2Coefficient (B j) (Dh j)) q=0 := by
  let f (q : ActualTorus d) := ‖z q‖
  have hm : AEMeasurable f μ := (Lp.aestronglyMeasurable z).norm.aemeasurable
  let S : Set (ActualTorus d) := {q | hm.mk f q<R}
  have hS : MeasurableSet S := measurableSet_lt hm.measurable_mk measurable_const
  have hzero : ∀ᵐ q ∂μ,q∈S→h q=0 := by
    filter_upwards [hSlack,hm.ae_eq_mk] with q hq he
    intro hs
    apply hq
    change f q<R
    rw [he]
    exact hs
  have hLoc : ∀ᵐ q ∂μ,∀ j,q∈S→Dh j q=0 :=
    ae_all_iff.mpr (fun j=>actual_centered_derivative_locality h (Dh j) S hS hzero j ts ht0 (hD j))
  have hRep : ∀ᵐ q ∂μ,∀ j,actualL2Coefficient (B j) (Dh j) q=B j (Dh j q) :=
    ae_all_iff.mpr (fun j=>actualL2Coefficient_rep (B j) (Dh j))
  filter_upwards [hLoc,hRep,hm.ae_eq_mk,actualLp_finset_sum_rep Finset.univ
    (fun j=>actualL2Coefficient (B j) (Dh j))] with q hl hr he hs
  intro hq
  have hqS : q∈S := by
    change hm.mk f q<R
    rw [←he]
    exact hq
  have hzero' (j : d) : Dh j q=0 := hl j hqS
  rw [hs]
  simp only [hr,hzero',map_zero,Finset.sum_const_zero]

theorem literal_periodic_contact_and_angle_from_translation
    (B : d→U→L[ℝ]U) (a : U) (R L : ℝ) (hR : 0<R) (hL : 0≤L)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (η ζ z : H2 μ U)
    (hη : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hz : z∈pointRadius μ R)
    (hZ : ∀ φ,⟪actualWeakTestValue φ,z⟫=⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,ζ⟫)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (ht : ∀ k,0<ts k) (ht0 : Tendsto ts atTop (𝓝 0))
    (hηLip : ∀ j t,‖actualTorusShift (actualCoordinateShift j t) η-η‖≤L*|t|)
    (ν : ℕ→Measure (ActualTorus d)) [∀ k,IsProbabilityMeasure (ν k)]
    (heven : ∀ k,MeasurePreserving (fun y : ActualTorus d=>-y) (ν k) (ν k))
    (hSupport : ∀ s : Set (ActualTorus d),s∈𝓝 0→ ∀ᶠ k in atTop,∀ᵐ y ∂(ν k),y∈s)
    (hbound : ∀ k,∀ᵐ y ∂(ν k),‖η-actualTorusShift y η‖≤L*ts k)
    (zs : ℕ→ActualTorusC1Test d U)
    (hRep : ∀ k,torusContinuousL2 (zs k).value=actualPeriodicAverage (ν k) z)
    (hJets : ∀ ε,0<ε→ε<R/2→∀ φ : ActualTorusC1Test d U,
      ∃ c : ℝ,0<c ∧ ∀ k q,‖(c*ts k) • actualExteriorContinuous B (actualSlackTest (R-ε) (zs k) φ) q‖≤ε) :
    ∃ Dh Dζ : d→H2 μ U,
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (η-ζ))
        atTop (𝓝 (Dh j))) ∧
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) ζ)
        atTop (𝓝 (Dζ j))) ∧
      z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Dζ i) ∧
      (∀ᵐ q ∂μ,‖z q‖<R→(∑ j,actualL2Coefficient (B j) (Dh j)) q=0) ∧
      0≤⟪z,∑ j,actualL2Coefficient (B j) (Dh j)⟫ := by
  obtain ⟨Dh,Dζ,hh,hζL,hzEq,hAngle⟩ := literal_periodic_angle_from_translation_bound B a R hCAR hExterior η ζ z
    hη hζ hmin ts ht0 (fun k=>(ht k).ne') L hL hηLip hZ
  have hSlack := literal_periodic_contact_residual_ae B a R L hR hL η ζ z hη hζ.1 hz hZ hmin ts ht
    ht0 ν heven hSupport hbound zs hRep hJets
  exact ⟨Dh,Dζ,hh,hζL,hzEq,actual_exterior_contact_from_residual B R (η-ζ) z Dh ts ht0 hh hSlack,hAngle⟩

#print axioms IwaniecMartin.actual_exterior_contact_from_residual
#print axioms IwaniecMartin.literal_periodic_contact_and_angle_from_translation
end IwaniecMartin
