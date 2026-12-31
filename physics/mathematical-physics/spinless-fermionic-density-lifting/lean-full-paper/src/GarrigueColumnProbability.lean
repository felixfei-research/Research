import GarrigueHilbertColumnMap
import GarrigueComplexIntegralNorm

noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [Countable ι]
local notation "L" => Lp ℂ 2 μ

def columnProbability (a:lp (fun _:ι=>L) 2) (x:X) : ℝ :=
  (∑' i,‖a i x‖ₑ^(2:ℝ)).toReal

theorem columnProbability_lintegral (a:lp (fun _:ι=>L) 2) :
    (∫⁻ x,∑' i,‖a i x‖ₑ^(2:ℝ) ∂μ)=ENNReal.ofReal (‖a‖^2) := by
  rw [lintegral_tsum (fun i=>((Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _)),hilbertColumn_norm_sq]
  simp_rw [lp_square_lintegral,ENNReal.rpow_ofNat,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (hilbertColumn_summable a)).symm

theorem columnProbability_ae_finite (a:lp (fun _:ι=>L) 2) :
    ∀ᵐ x ∂μ,(∑' i,‖a i x‖ₑ^(2:ℝ))≠⊤ := by
  have hm : AEMeasurable (fun x=>∑' i,‖a i x‖ₑ^(2:ℝ)) μ :=
    AEMeasurable.ennreal_tsum fun i=>(Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _
  exact (ae_lt_top' hm (by rw [columnProbability_lintegral]; exact ENNReal.ofReal_ne_top)).mono fun x hx=>hx.ne

theorem columnProbability_integrable (a:lp (fun _:ι=>L) 2) :
    Integrable (columnProbability a) μ := by
  have hm : AEMeasurable (fun x=>∑' i,‖a i x‖ₑ^(2:ℝ)) μ :=
    AEMeasurable.ennreal_tsum fun i=>(Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _
  refine ⟨hm.ennreal_toReal.aestronglyMeasurable,?_⟩
  change (∫⁻ x,‖columnProbability a x‖ₑ ∂μ)<⊤
  have hEq : (fun x=>‖columnProbability a x‖ₑ)=ᵐ[μ] (fun x=>∑' i,‖a i x‖ₑ^(2:ℝ)) :=
    (columnProbability_ae_finite a).mono fun x hx=>by
      unfold columnProbability
      change ‖(∑' i,‖a i x‖ₑ^(2:ℝ)).toReal‖ₑ=(∑' i,‖a i x‖ₑ^(2:ℝ))

      rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx]
  rw [lintegral_congr_ae hEq,columnProbability_lintegral]
  exact ENNReal.ofReal_lt_top

theorem columnProbability_mass (a:lp (fun _:ι=>L) 2) :
    (∫ x,columnProbability a x ∂μ)=‖a‖^2 := by
  unfold columnProbability
  rw [integral_toReal (AEMeasurable.ennreal_tsum fun i=>(Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _)
    ((columnProbability_ae_finite a).mono fun _ hx=>lt_top_iff_ne_top.mpr hx),columnProbability_lintegral,
    ENNReal.toReal_ofReal (sq_nonneg _)]

theorem columnProbability_ae_tsum (a:lp (fun _:ι=>L) 2) :
    (columnProbability a)=ᵐ[μ] (fun x=>∑' i,‖a i x‖^2) := by
  filter_upwards [columnProbability_ae_finite a] with x hx
  unfold columnProbability
  rw [ENNReal.tsum_toReal_eq]
  · congr 1;funext i
    rw [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm]
  · intro i
    rw [ENNReal.rpow_ofNat]
    exact ENNReal.pow_ne_top enorm_ne_top

#print axioms columnProbability_lintegral
#print axioms columnProbability_ae_finite
#print axioms columnProbability_integrable
#print axioms columnProbability_mass
#print axioms columnProbability_ae_tsum
end GarrigueFull
