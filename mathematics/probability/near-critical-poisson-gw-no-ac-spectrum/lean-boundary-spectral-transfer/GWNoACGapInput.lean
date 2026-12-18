import GWNoACFull
import GWNoACHighEndpoint

open scoped ENNReal
open MeasureTheory Set Function
noncomputable section
namespace GWNoAC

theorem mobius_label_composition (E d : ℝ) (f : HyperbolicL2) :
    T_g (E+d) f =
      T_g E (pullL2 (shiftU d).symm (MeasurePreserving.symm (shiftU d) (shift_area d)) f) := by
  have h : (moebiusU (E+d)).symm=(moebiusU E).symm.trans (shiftU d).symm := by
    ext z
    change -(z.val)⁻¹+((-(E+d):ℝ):ℂ)=(-(z.val)⁻¹+((-E:ℝ):ℂ))+((-d:ℝ):ℂ)
    push_cast
    ring
  unfold T_g
  rw [←pullL2_trans (T:=(moebiusU E).symm) (S:=(shiftU d).symm)
      (MeasurePreserving.symm (moebiusU E) (moebius_area E))
      (MeasurePreserving.symm (shiftU d) (shift_area d))]
  have aux (T S : Upper ≃ᵐ Upper) (hTS : T=S)
      (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
      (hS : MeasurePreserving S hyperbolicArea hyperbolicArea) : pullL2 T hT f = pullL2 S hS f := by
    subst S
    rfl
  exact aux _ _ h _ _

/-- Remaining model and smoothing inputs on the actual hyperbolic space.
Only the bounded-energy relative gap is an input. -/
structure ConcreteBoundaryInputs (κ C q c s E : ℝ) (D δ : Measure ℝ) (ν : Measure ℂ) where
  nonnegative : ∀ᵐ z ∂ν, 0≤z.im
  schurLaw : ν=cavityMixture (c*s) E D ν
  labels : D = ENNReal.ofReal (zeroFinite (c*(1-s))) • Measure.dirac 0 +
      ENNReal.ofReal (singletonFinite (c*(1-s))) • Measure.dirac (-1/E) +
      ENNReal.ofReal (1-zeroFinite (c*(1-s))-singletonFinite (c*(1-s))) • δ
  kernel : ℂ → HyperbolicL2
  measurableKernel : StronglyMeasurable kernel
  constant : ℝ
  kernelBound : ∀ z, ‖kernel z‖≤constant
  nonzero : (∀ᵐ z ∂ν,0<z.im) → smooth kernel ν ≠ 0
  convolution : ∀ j≥2, ‖smooth kernel (jSumLaw ν j)‖≤C*(j:ℝ)^q*‖smooth kernel ν‖
  measurableOps : ∀ x,StronglyMeasurable (fun d => T_g (E+d) x)
  equivariance : ∀ d z, kernel (mobius (E+d) z) = T_g (E+d) (kernel z)
  lowGap : |E|≤4 → ∀ v, κ*‖v‖^2≤‖v-T_h E v‖^2+‖T_g E v-T_h E (T_g E v)‖^2

def concrete_to_Boundary {κ C q c s E : ℝ} {D δ : Measure ℝ} {ν : Measure ℂ}
    (hκ : κ≤4-2*Real.sqrt 3) (S : ConcreteBoundaryInputs κ C q c s E D δ ν) :
    BoundarySmoothing HyperbolicL2 κ C q c s E D δ ν where
  nonnegative := S.nonnegative
  schurLaw := S.schurLaw
  labels := S.labels
  kernel := S.kernel
  measurableKernel := S.measurableKernel
  constant := S.constant
  kernelBound := S.kernelBound
  nonzero := S.nonzero
  convolution := S.convolution
  operators := fun d => T_g (E+d)
  measurableOps := S.measurableOps
  U := T_g E
  H := T_h E
  equivariance := S.equivariance
  zeroOp := by rw [add_zero]
  singletonOp := mobius_label_composition E (-1/E)
  n := if |E|≤4 then 1 else 3
  smallOrLarge := by split <;> simp
  relativeGap := by
    intro v
    by_cases hE : |E|≤4
    · simpa only [hE,if_true,Function.iterate_one] using S.lowGap hE v
    · rw [if_neg hE]
      exact (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans
        (actual_high_energy_gap E (le_of_lt (lt_of_not_ge hE)) v)

#print axioms concrete_to_Boundary
end GWNoAC
