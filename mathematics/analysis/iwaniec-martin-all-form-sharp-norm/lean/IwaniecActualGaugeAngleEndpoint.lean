import IwaniecActualCoclosedGauge

/-! The physical coclosed gauge is now obtained from its actual weak
kernel definition. Combining with the true centered Hodge identity,
equation (2.3) is derived without a separate coclosed assumption, once
the physical exterior Clifford realization and strong first-order
limits are supplied. -/
set_option maxHeartbeats 1600000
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

theorem literal_periodic_exterior_angle_from_actual_gauge (B : d→U→L[ℝ]U) (a : U) (R : ℝ)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (η ζ : H2 μ U) (hη : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : ζ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (Dh Dζ : d→H2 μ U)
    (hh : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (η-ζ)) atTop (𝓝 (Dh j)))
    (hζL : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) ζ) atTop (𝓝 (Dζ j)))
    (z : H2 μ U) (hZ : z=actualConstantL2 a+∑ i,actualL2Coefficient (B i) (Dζ i)) :
    0≤⟪z,∑ i,actualL2Coefficient (B i) (Dh i)⟫ := by
  have hζfix : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) ζ=ζ := hζ.1
  have hhfix : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) (η-ζ)=η-ζ := by
    rw [map_sub,hη,hζfix]
  have hδh := actual_gauge_coclosed_from_centered_limits B hExterior (η-ζ) Dh ts hhfix ht0 htn hh
  have hδζ := actual_gauge_coclosed_from_centered_limits B hExterior ζ Dζ ts hζfix ht0 htn hζL
  exact literal_periodic_centered_exterior_angle B a R hCAR η ζ hζ hmin
    (fun k j=>actualCoordinateShift j (ts k)) ts Dh Dζ hh hζL hδh hδζ z hZ

#print axioms IwaniecMartin.literal_periodic_exterior_angle_from_actual_gauge
end IwaniecMartin
