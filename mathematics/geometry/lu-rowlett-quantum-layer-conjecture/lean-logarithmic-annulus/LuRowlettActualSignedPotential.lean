import LuRowlettActualKernelFubini
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Analysis.Convex.Integral
open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

def signedKernelPotential (ν:SignedMeasure ℂ) (w:ℂ) :=
  kernelPotential ν.toJordanDecomposition.posPart w-kernelPotential ν.toJordanDecomposition.negPart w

def variationMass (ν:SignedMeasure ℂ) :ℝ := ν.totalVariation.real univ

local instance (ν:SignedMeasure ℂ) : IsFiniteMeasure ν.totalVariation := by
  unfold SignedMeasure.totalVariation; infer_instance

theorem positivePart_le_variation (ν:SignedMeasure ℂ) : ν.toJordanDecomposition.posPart≤ν.totalVariation := by
  unfold SignedMeasure.totalVariation
  exact Measure.le_add_right le_rfl

theorem negativePart_le_variation (ν:SignedMeasure ℂ) : ν.toJordanDecomposition.negPart≤ν.totalVariation := by
  unfold SignedMeasure.totalVariation
  exact Measure.le_add_left le_rfl

theorem signedPotentialAbsBoundAE (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) :
    ∀ᵐ w ∂annulusMeasure,|signedKernelPotential ν w|≤∫ η,|nearKernel w η| ∂ν.totalVariation := by
  filter_upwards [(nearKernelProdIntegrable ν.totalVariation hν).prod_right_ae] with w hw
  have hp:=hw.mono_measure (positivePart_le_variation ν)
  have hn:=hw.mono_measure (negativePart_le_variation ν)
  unfold signedKernelPotential kernelPotential
  calc
    _ ≤ |∫ η,nearKernel w η ∂ν.toJordanDecomposition.posPart|+
        |∫ η,nearKernel w η ∂ν.toJordanDecomposition.negPart| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ (∫ η,|nearKernel w η| ∂ν.toJordanDecomposition.posPart)+
        (∫ η,|nearKernel w η| ∂ν.toJordanDecomposition.negPart) := by
          apply add_le_add <;> simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun η=>nearKernel w η)
    _ = _ := by
      unfold SignedMeasure.totalVariation
      rw [integral_add_measure hp.abs hn.abs]

theorem signedKernelPotentialIntegrable (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) : IntegrableOn (signedKernelPotential ν) annulus volume :=
  (kernelPotentialIntegrable ν.toJordanDecomposition.posPart (ae_mono (positivePart_le_variation ν) hν)).sub
    (kernelPotentialIntegrable ν.toJordanDecomposition.negPart (ae_mono (negativePart_le_variation ν) hν))

theorem signedKernelPotentialAbsIntegralBound (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) :
    (∫ w in annulus,|signedKernelPotential ν w|)≤kernelIntegralBound*variationMass ν := by
  have hi:Integrable (fun p : ℂ × ℂ => |nearKernel p.1 p.2|) (annulusMeasure.prod ν.totalVariation):=(nearKernelProdIntegrable ν.totalVariation hν).abs
  calc
    _ ≤ ∫ w,∫ η,|nearKernel w η| ∂ν.totalVariation ∂annulusMeasure :=
      integral_mono_ae (signedKernelPotentialIntegrable ν hν).abs hi.integral_prod_left (signedPotentialAbsBoundAE ν hν)
    _ = ∫ p : ℂ × ℂ,|nearKernel p.1 p.2| ∂annulusMeasure.prod ν.totalVariation := (integral_prod _ hi).symm
    _ ≤ _ := nearKernelAbsProdBound ν.totalVariation hν

theorem variationMassNonneg (ν:SignedMeasure ℂ) : 0≤variationMass ν:=ENNReal.toReal_nonneg

#print axioms signedPotentialAbsBoundAE
#print axioms signedKernelPotentialAbsIntegralBound
end LuRowlettLogPotential
