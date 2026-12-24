import IwaniecActualGaugeTranslation

/-! The two analytic inputs of the original contact argument are now
constructed: the actual smooth primitive gives a quantitative shift bound
even after projection, and a concrete product mollifier provides the
uniformly scaled jet test and true weighted L² average. -/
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

theorem actual_mollifier_scaled_jet_test (B : d→U→L[ℝ]U)
    (R : ℝ) (hR : 0<R) (z : H2 μ U) (hz : z∈pointRadius μ R)
    (S : ℝ) (φ : ActualTorusC1Test d U) (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ k q,
      ‖(c*actualMollifierStep k) • actualExteriorContinuous B
        (actualSlackTest S (actualMollifiedC1 (actualMollifierKernel k) z) φ) q‖≤ε := by
  let A := R*(actualBumpJetCost/actualBumpMass)
  let zs (k : ℕ) := actualMollifiedC1 (actualMollifierKernel k) z
  have hA : 0≤A := mul_nonneg hR.le (div_nonneg actual_bump_jetcost_nonneg actual_bump_mass_pos.le)
  have hZ (k : ℕ) := actual_mollified_kernel_jet_bound (actualMollifierKernel k) z R hR.le hz
    (actual_product_kernel_nonnegative _ _ _) (actual_product_kernel_mass _ _ _)
  apply actual_scaled_slack_test_exterior_bound B R A hR.le hA actualMollifierStep actualMollifierStep_pos
    (fun k=>(actualMollifierStep_lt_half k).le.trans (by norm_num)) zs (fun k=> (hZ k).1) _ S φ ε hε
  intro k j q
  have h := mul_le_mul_of_nonneg_left ((hZ k).2 j q) (actualMollifierStep_pos k).le
  calc
    _ ≤ actualMollifierStep k * (R*∫ r,|(actualMollifierKernel k).jet j r| ∂μ) := h
    _ = R*(actualMollifierStep k *(∫ r,|(actualMollifierKernel k).jet j r| ∂μ)) := by ring
    _ = A := by unfold actualMollifierKernel; rw [actual_product_kernel_jet_cost]

theorem literal_periodic_contact_and_angle_concrete
    (B : d→U→L[ℝ]U) (a : U) (R : ℝ) (hR : 0<R)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (φ : ActualTorusC1Test d U) (ζ z : H2 μ U)
    (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hz : z∈pointRadius μ R)
    (hZ : ∀ ψ,⟪actualWeakTestValue ψ,z⟫=⟪actualWeakTestValue ψ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) ψ,ζ⟫)
    (hmin : ‖weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) (actualWeakTestValue φ)-ζ‖=
      ⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,
        ‖weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) (actualWeakTestValue φ)-(v:H2 μ U)‖) :
    let η := weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) (actualWeakTestValue φ)
    ∃ Dh Dζ : d→H2 μ U,
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k)) (actualMollifierStep k) (η-ζ))
        atTop (𝓝 (Dh j))) ∧
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (actualMollifierStep k)) (actualMollifierStep k) ζ)
        atTop (𝓝 (Dζ j))) ∧
      z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Dζ i) ∧
      (∀ᵐ q ∂μ,‖z q‖<R→(∑ j,actualL2Coefficient (B j) (Dh j)) q=0) ∧
      0≤⟪z,∑ j,actualL2Coefficient (B j) (Dh j)⟫ := by
  let A : d→U→L[ℝ]U := fun j=>(B j).adjoint
  let η := weakGaugePi μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)
  let L := ∑ j,‖φ.jet j‖
  have hL : 0≤L := Finset.sum_nonneg (fun j _=>norm_nonneg _)
  have hshift := actual_projected_primitive_kernel_shift A φ
  let zs (k : ℕ) := actualMollifiedC1 (actualMollifierKernel k) z
  have hRep (k : ℕ) : torusContinuousL2 (zs k).value=actualPeriodicAverage (actualMollifierMeasure k) z :=
    actual_convolution_represents_average _ z (actual_product_kernel_nonnegative _ _ _) (actual_product_kernel_mass _ _ _)
  exact literal_periodic_contact_and_angle_from_translation B a R L hR hL hCAR hExterior η ζ z
    (weakGaugePi_idem μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)) hζ hz hZ hmin
    actualMollifierStep actualMollifierStep_pos actualMollifierStep_to_zero hshift.1
    actualMollifierMeasure actual_mollifier_even_measure actual_mollifier_support_shrinks hshift.2
    zs hRep (fun ε hε _ ψ=>actual_mollifier_scaled_jet_test B R hR z hz (R-ε) ψ ε hε)

#print axioms IwaniecMartin.actual_mollifier_scaled_jet_test
#print axioms IwaniecMartin.literal_periodic_contact_and_angle_concrete
end IwaniecMartin
