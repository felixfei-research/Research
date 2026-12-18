import GWNoACCavity
import GWNoACFixedPoint
import GWNoACLabels
import Mathlib.MeasureTheory.Integral.Prod

open scoped ENNReal BigOperators
open Set MeasureTheory Function
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def smooth (K : ℂ → F) (ν : Measure ℂ) : F := ∫ z, K z ∂ν

theorem jSumLaw_one (ν : Measure ℂ) [IsProbabilityMeasure ν] : jSumLaw ν 1 = ν := by
  unfold jSumLaw
  simp only [Fin.sum_univ_one]
  exact (measurePreserving_eval (μ:=fun _ : Fin 1=>ν) (0:Fin 1)).map_eq

theorem smooth_cavity_series (x E : ℝ) (D : Measure ℝ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (K : ℂ → F) (hK : StronglyMeasurable K) (M : ℝ) (hM : ∀ z, ‖K z‖ ≤ M)
    (hLaw : ν = cavityMixture x E D ν) :
    HasSum (fun j : ℕ => (conditionedWeight x j).toReal •
      smooth K (randomMobius E D (jSumLaw ν j))) (smooth K ν) := by
  have hi : Integrable K ν := Integrable.of_bound hK.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  have hs : Integrable K (cavityMixture x E D ν) := hLaw ▸ hi
  have he : smooth K (cavityMixture x E D ν) = smooth K ν := congrArg (smooth K) hLaw.symm
  rw [← he]
  unfold cavityMixture at hs
  simpa only [smooth,cavityMixture,integral_smul_measure] using hasSum_integral_measure hs

theorem smooth_cavity_split (x E : ℝ) (D : Measure ℝ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (K : ℂ → F) (hK : StronglyMeasurable K) (M : ℝ) (hM : ∀ z, ‖K z‖ ≤ M)
    (hLaw : ν = cavityMixture x E D ν) :
    smooth K ν = (conditionedWeight x 1).toReal • smooth K (randomMobius E D ν)
      + ∑' k : ℕ, (conditionedWeight x (k+2)).toReal • smooth K (randomMobius E D (jSumLaw ν (k+2))) := by
  have hs := smooth_cavity_series x E D ν K hK M hM hLaw
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ,jSumLaw_one,conditionedWeight]

def randomIsometryAverage (D : Measure ℝ) (T : ℝ → F ≃ₗᵢ[ℝ] F)
    [IsProbabilityMeasure D] (hT : ∀ v, StronglyMeasurable (fun d => T d v)) : F →ₗ[ℝ] F where
  toFun v := ∫ d, T d v ∂D
  map_add' x y := by
    simp only [map_add]
    exact integral_add (Integrable.of_bound (hT x).aestronglyMeasurable ‖x‖ (by simp))
      (Integrable.of_bound (hT y).aestronglyMeasurable ‖y‖ (by simp))
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply]
    exact integral_smul _ _

theorem average_norm (D : Measure ℝ) [IsProbabilityMeasure D] (T : ℝ → F ≃ₗᵢ[ℝ] F)
    (hT : ∀ v, StronglyMeasurable (fun d => T d v)) (v : F) :
    ‖randomIsometryAverage D T hT v‖ ≤ ‖v‖ := by
  change ‖∫ d, T d v ∂D‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  simp

theorem smooth_mobius_average (E : ℝ) (D : Measure ℝ) [IsProbabilityMeasure D]
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (K : ℂ → F) (hK : StronglyMeasurable K)
    (M : ℝ) (hM : ∀ z, ‖K z‖ ≤ M)
    (T : ℝ → F ≃ₗᵢ[ℝ] F) (hT : ∀ v, StronglyMeasurable (fun d => T d v))
    (covariance : ∀ d z, K (mobius (E+d) z) = T d (K z)) :
    smooth K (randomMobius E D ν) = randomIsometryAverage D T hT (smooth K ν) := by
  have hf := measurable_random_mobius E
  let g : Prod ℝ ℂ → F := fun y => K (mobius (E+y.1) y.2)
  have hi : Integrable g (D.prod ν) :=
    Integrable.of_bound (hK.comp_measurable hf).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => hM _)
  unfold smooth randomMobius
  rw [integral_map hf.aemeasurable hK.aestronglyMeasurable]
  rw [integral_prod g hi]
  change (∫ d, ∫ z, K (mobius (E+d) z) ∂ν ∂D) = ∫ d, T d (∫ z,K z ∂ν) ∂D
  apply integral_congr_ae
  filter_upwards with d
  simp only [covariance]
  exact ((T d).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
     (Integrable.of_bound (μ:=ν) hK.aestronglyMeasurable M (Filter.Eventually.of_forall hM)))

#print axioms smooth_cavity_split
#print axioms smooth_mobius_average
end GWNoAC
