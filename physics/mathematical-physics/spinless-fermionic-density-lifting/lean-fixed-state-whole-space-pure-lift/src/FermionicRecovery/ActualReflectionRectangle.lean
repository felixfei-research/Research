import FermionicRecovery.ActualLocalReflection
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrate the actual weak reflection comparison on a rectangle
Both the derivative and the configuration difference are charged on the
same interval×transverse event. The event is arbitrary; later it is
the unchanged remaining coordinates of the relative cube.
-/
open MeasureTheory Set Filter Function
namespace FermionicRecovery
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

theorem actual_local_reflection_on_rectangle
    (b a : ℝ × (ι → ℝ) → ℝ) (hb : Measurable b) (ha : Measurable a)
    (hb₂ : Integrable (fun z => b z^2) (FermionicReservoir.AxisTensorVol ι))
    (ha₂ : Integrable (fun z => a z^2) (FermionicReservoir.AxisTensorVol ι))
    (hW : FermionicReservoir.IsFirstAxisWeakDerivative b a) {s : ℝ} (hs : 0 ≤ s)
    (A : Set (ι → ℝ)) :
    (∫ z in Icc (-s) s ×ˢ A, (b z-b (-z.1,z.2))^2 ∂(FermionicReservoir.AxisTensorVol ι)) ≤
      4*s^2 * ∫ z in Icc (-s) s ×ˢ A, a z^2 ∂(FermionicReservoir.AxisTensorVol ι) := by
  let μ₀ := (volume : Measure ℝ)
  let ν₀ := (volume : Measure (ι → ℝ))
  let μ := μ₀.restrict (Icc (-s) s)
  let ν := ν₀.restrict A
  let F (z : ℝ × (ι → ℝ)) := (b z-b (-z.1,z.2))^2
  let G (z : ℝ × (ι → ℝ)) := a z^2
  have hM : MeasurePreserving (fun z : ℝ × (ι → ℝ) => (-z.1,z.2))
      (μ₀.prod ν₀) (μ₀.prod ν₀) := (actual_real_volume_reflect).prod (MeasurePreserving.id ν₀)
  have hMF : Measurable F := (hb.sub (hb.comp hM.measurable)).pow_const 2
  have hBneg : Integrable (fun z : ℝ × (ι → ℝ) => b (-z.1,z.2)^2) (μ₀.prod ν₀) :=
    hM.integrable_comp_of_integrable hb₂
  have hF₀ : Integrable F (μ₀.prod ν₀) := by
    apply ((hb₂.add hBneg).const_mul (2:ℝ)).mono' hMF.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖(b z-b (-z.1,z.2))^2‖ ≤ 2*(b z^2+b (-z.1,z.2)^2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (b z+b (-z.1,z.2))]
  have hR : μ.prod ν = (μ₀.prod ν₀).restrict (Icc (-s) s ×ˢ A) := Measure.prod_restrict _ _
  have hF : Integrable F (μ.prod ν) := hR.symm ▸ hF₀.integrableOn
  have hG : Integrable G (μ.prod ν) := hR.symm ▸ ha₂.integrableOn
  have hPer := genuine_weak_first_axis_local_reflection b a hb ha hb₂ ha₂ hW hs
  have hPerA : ∀ᵐ y ∂ν, (∫ t, F (t,y) ∂μ) ≤ (4*s^2)*(∫ t, G (t,y) ∂μ) :=
    ae_restrict_of_ae hPer
  change (∫ z, F z ∂(μ₀.prod ν₀).restrict (Icc (-s) s ×ˢ A)) ≤
    4*s^2 * ∫ z, G z ∂(μ₀.prod ν₀).restrict (Icc (-s) s ×ˢ A)
  rw [← hR,integral_prod_symm _ hF,integral_prod_symm _ hG,← integral_const_mul]
  exact integral_mono_ae hF.integral_prod_right (hG.integral_prod_right.const_mul _) hPerA

end FermionicRecovery
