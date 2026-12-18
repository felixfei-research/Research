import GibbsFullSiteLaw
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary

def outsideSite (z : ℤ) : Configuration → {j : ℤ // j ≠ z} → Bool :=
  fun x j => x j.val
theorem outsideSite_measurable (z : ℤ) : Measurable (outsideSite z) :=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.val)
theorem outsideSite_update (z : ℤ) (b : Bool) (x : Configuration) :
    outsideSite z (update x z b) = outsideSite z x :=
  funext (fun j=>update_of_ne j.property _ _)

theorem actual_pair_singleton_DLR_conditional (a : ℕ→ℝ) (z : ℤ) (ν : Measure Configuration)
    (hinv : pairHeatBathLaw a z ν = ν)
    (B : Set ({j : ℤ // j ≠ z} → Bool)) (hB : MeasurableSet B) :
    ν ((outsideSite z ⁻¹' B) ∩ (fun x : Configuration => x z) ⁻¹' {true}) =
      ∫⁻ x in outsideSite z ⁻¹' B, ((generalPairKernel a z x).toNNReal : ℝ≥0∞) ∂ν := by
  have hS : MeasurableSet (outsideSite z ⁻¹' B) := outsideSite_measurable z hB
  have hC : MeasurableSet ((fun x : Configuration => x z) ⁻¹' {true}) :=
    measurable_pi_apply z (measurableSet_singleton _)
  conv_lhs => rw [← hinv]
  unfold pairHeatBathLaw
  rw [Measure.add_apply,Measure.map_apply (configuration_update_continuous z true).measurable (hS.inter hC),
    Measure.map_apply (configuration_update_continuous z false).measurable (hS.inter hC)]
  have hT : (fun x : Configuration => update x z true) ⁻¹'
      ((outsideSite z ⁻¹' B) ∩ (fun x : Configuration=>x z) ⁻¹' {true}) = outsideSite z ⁻¹' B := by
    ext x
    simp [outsideSite_update,update_self]
  have hF : (fun x : Configuration => update x z false) ⁻¹'
      ((outsideSite z ⁻¹' B) ∩ (fun x : Configuration=>x z) ⁻¹' {true}) = ∅ := by
    ext x
    simp [update_self]
  rw [hT,hF,measure_empty,add_zero,withDensity_apply _ hS]
#print axioms actual_pair_singleton_DLR_conditional
end GibbsFit.Binary

