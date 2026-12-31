import GarrigueColumnProbability

noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [Countable ι]
local notation "L" => Lp ℂ 2 μ

theorem columnProbability_restrict_lintegral (a:lp (fun _:ι=>L) 2) (S:Set X) :
    (∫⁻ x in S,∑' i,‖a i x‖ₑ^(2:ℝ) ∂μ)≠⊤ :=
  ne_top_of_le_ne_top (by rw [columnProbability_lintegral]; exact ENNReal.ofReal_ne_top)
    (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))

theorem columnProbability_restrict (a:lp (fun _:ι=>L) 2) (S:Set X) :
    (∫ x in S,columnProbability a x ∂μ)=∑' i,∫ x in S,‖a i x‖^2 ∂μ := by
  have hM i : AEMeasurable (fun x=>‖a i x‖ₑ^(2:ℝ)) (μ.restrict S) :=
    ((Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _).mono_measure Measure.restrict_le_self
  unfold columnProbability
  rw [integral_toReal (AEMeasurable.ennreal_tsum hM)
    ((columnProbability_ae_finite a).filter_mono (ae_mono Measure.restrict_le_self) |>.mono fun _ hx=>lt_top_iff_ne_top.mpr hx),
    lintegral_tsum hM,ENNReal.tsum_toReal_eq]
  · congr 1;funext i
    rw [←integral_toReal (hM i) (Eventually.of_forall fun x=>by
      rw [ENNReal.rpow_ofNat]; exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top enorm_ne_top))]
    congr 1;funext x
    rw [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm]
  · intro i
    change (∫⁻ x in S,‖a i x‖ₑ^(2:ℝ) ∂μ)≠⊤
    apply ne_top_of_le_ne_top (b:=∫⁻ x,‖a i x‖ₑ^(2:ℝ) ∂μ) (by rw [lp_square_lintegral,ENNReal.rpow_ofNat]; exact ENNReal.pow_ne_top enorm_ne_top)
    exact lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)

theorem columnProbability_restrict_summable (a:lp (fun _:ι=>L) 2) (S:Set X) :
    Summable (fun i=>∫ x in S,‖a i x‖^2 ∂μ) := by
  apply Summable.of_nonneg_of_le (fun i=>integral_nonneg fun _=>sq_nonneg _) _
    (hilbertColumn_summable a)
  intro i
  have hi : Integrable (fun x=>‖a i x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (a i)).aestronglyMeasurable).mp (Lp.memLp (a i))
  have hU : (∫ x in S,‖a i x‖^2 ∂μ)≤∫ x,‖a i x‖^2 ∂μ := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x=>sq_nonneg ‖a i x‖) hi
  refine hU.trans_eq ?_
  calc
    _ = ∫ x,(‖a i x‖ₑ^(2:ℝ)).toReal ∂μ := by simp only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm]
    _ = _ := by
      rw [integral_toReal ((Lp.memLp (a i)).aestronglyMeasurable.enorm.pow_const _)
    (Eventually.of_forall fun x=>by rw [ENNReal.rpow_ofNat]; exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top enorm_ne_top)),
    lp_square_lintegral,ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm]

#print axioms columnProbability_restrict
#print axioms columnProbability_restrict_summable
end GarrigueFull
