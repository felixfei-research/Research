import IwaniecActualVectorDerivative

/-! Original §2: the actual minimizer translation contraction transfers
the input potential's first-order translation bound to the minimizing
potential. Spectral derivative existence now supplies the strong
centered derivatives. The physical weak exterior constraint identifies
the actual exterior field via Fourier totality, discharging another
independent representation input in the angle. -/
set_option maxHeartbeats 2100000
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

theorem actual_centered_bound_of_two_shifts (u : H2 μ U) (j : d) (t L : ℝ)
    (ht : t≠0) (hL : 0≤L)
    (hp : ‖actualTorusShift (actualCoordinateShift j t) u-u‖≤L*|t|)
    (hm : ‖actualTorusShift (actualCoordinateShift j (-t)) u-u‖≤L*|t|) :
    ‖actualCenteredDifference (actualCoordinateShift j t) t u‖≤L := by
  rw [actualCenteredDifference_apply,←actualCoordinateShift_neg,norm_smul,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h1 : ‖actualTorusShift (actualCoordinateShift j t) u-
      actualTorusShift (actualCoordinateShift j (-t)) u‖≤2*(L*|t|) := by
    calc
      _ = ‖(actualTorusShift (actualCoordinateShift j t) u-u)-
          (actualTorusShift (actualCoordinateShift j (-t)) u-u)‖ := by congr 1; abel
      _ ≤ ‖actualTorusShift (actualCoordinateShift j t) u-u‖+
          ‖actualTorusShift (actualCoordinateShift j (-t)) u-u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hp,hm]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0≤2*|t|))
  apply h2.trans_eq
  field_simp [abs_ne_zero.mpr ht]

theorem actual_periodic_minimizer_strong_derivatives (B : d→U→L[ℝ]U)
    (a : U) (R : ℝ) (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (L : ℝ) (hL : 0≤L)
    (hη : ∀ j t,‖actualTorusShift (actualCoordinateShift j t) η-η‖≤L*|t|) :
    ∃ Dh Dζ : d→H2 μ U,
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (η-ζ))
        atTop (𝓝 (Dh j))) ∧
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) ζ)
        atTop (𝓝 (Dζ j))) := by
  have hζbound (j : d) (t : ℝ) : ‖actualTorusShift (actualCoordinateShift j t) ζ-ζ‖≤L*|t| :=
    (literal_periodic_minimizer_translation_contraction (fun j=>(B j).adjoint) a R _ η ζ hζ hmin).trans (hη j t)
  have hηC (j : d) (k : ℕ) : ‖actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) η‖≤L :=
    actual_centered_bound_of_two_shifts η j (ts k) L (htn k) hL (hη j _) (by simpa using hη j (-(ts k)))
  have hζC (j : d) (k : ℕ) : ‖actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) ζ‖≤L :=
    actual_centered_bound_of_two_shifts ζ j (ts k) L (htn k) hL (hζbound j _) (by simpa using hζbound j (-(ts k)))
  have hhC (j : d) (k : ℕ) : ‖actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (η-ζ)‖≤2*L := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith only [hηC j k,hζC j k])
  choose Dh hh using fun j=>actual_real_centered_derivative_exists (η-ζ) j ts ht0 htn (2*L) (hhC j)
  choose Dζ hz using fun j=>actual_real_centered_derivative_exists ζ j ts ht0 htn L (hζC j)
  exact ⟨Dh,Dζ,hh,hz⟩

theorem actualExteriorContinuous_L2_adjoint (B : d→U→L[ℝ]U) (φ : ActualTorusC1Test d U) :
    actualWeakTestAdjoint (fun j=>(B j).adjoint) φ =
      -(torusContinuousL2 (actualExteriorContinuous (fun j=>(B j).adjoint) φ)) := by
  unfold actualWeakTestAdjoint
  rw [←map_neg]
  congr 1

theorem actual_periodic_weak_exterior_from_centered (B : d→U→L[ℝ]U) (a : U)
    (u z : H2 μ U) (Du : d→H2 μ U) (ts : ℕ→ℝ)
    (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (hDu : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
      atTop (𝓝 (Du j)))
    (hWeak : ∀ φ : ActualTorusC1Test d U,⟪actualWeakTestValue φ,z⟫=
      ⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,u⟫) :
    z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Du i) := by
  let h := z-(actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Du i))
  suffices hh : h=0 by exact sub_eq_zero.mp hh
  have hMode (φ : ActualTorusC1Test d U)
      (hφ : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k)
        (actualWeakTestValue φ)) atTop (𝓝 (torusContinuousL2 (φ.jet j)))) :
      ⟪h,actualWeakTestValue φ⟫=0 := by
    have hE := actual_centered_weak_adjoint_limit (fun j=>(B j).adjoint) u Du φ ts hDu hφ
    simp only [ContinuousLinearMap.adjoint_adjoint] at hE
    have hw := hWeak φ
    rw [actualExteriorContinuous_L2_adjoint,inner_neg_left,real_inner_comm u
      (torusContinuousL2 (actualExteriorContinuous (fun j=>(B j).adjoint) φ))] at hw
    unfold h
    rw [inner_sub_left,inner_add_left,real_inner_comm (actualWeakTestValue φ) z,
      real_inner_comm (actualWeakTestValue φ) (actualConstantL2 a),hE,hw]
    ring
  apply actual_fourier_modes_total h
  · intro k v
    exact hMode (actualFourierRealTest k v) (fun j=>actualFourier_real_centered_limit k v j ts ht0 htn)
  · intro k v
    exact hMode (actualFourierImagTest k v) (fun j=>actualFourier_imag_centered_limit k v j ts ht0 htn)

theorem literal_periodic_angle_from_translation_bound (B : d→U→L[ℝ]U) (a : U) (R : ℝ)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (η ζ z : H2 μ U)
    (hη : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (L : ℝ) (hL : 0≤L)
    (hηLip : ∀ j t,‖actualTorusShift (actualCoordinateShift j t) η-η‖≤L*|t|)
    (hWeak : ∀ φ : ActualTorusC1Test d U,⟪actualWeakTestValue φ,z⟫=
      ⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,ζ⟫) :
    ∃ Dh Dζ : d→H2 μ U,
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (η-ζ))
        atTop (𝓝 (Dh j))) ∧
      (∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) ζ)
        atTop (𝓝 (Dζ j))) ∧
      z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Dζ i) ∧
      0≤⟪z,∑ i,actualL2Coefficient (B i) (Dh i)⟫ := by
  obtain ⟨Dh,Dζ,hh,hζL⟩ := actual_periodic_minimizer_strong_derivatives B a R η ζ hζ hmin
    ts ht0 htn L hL hηLip
  have hZ := actual_periodic_weak_exterior_from_centered B a ζ z Dζ ts ht0 htn hζL hWeak
  exact ⟨Dh,Dζ,hh,hζL,hZ,literal_periodic_exterior_angle_from_actual_gauge B a R hCAR hExterior
    η ζ hη hζ hmin ts ht0 htn Dh Dζ hh hζL z hZ⟩

#print axioms IwaniecMartin.actual_centered_bound_of_two_shifts
#print axioms IwaniecMartin.actual_periodic_minimizer_strong_derivatives
#print axioms IwaniecMartin.actual_periodic_weak_exterior_from_centered
#print axioms IwaniecMartin.literal_periodic_angle_from_translation_bound
end IwaniecMartin
