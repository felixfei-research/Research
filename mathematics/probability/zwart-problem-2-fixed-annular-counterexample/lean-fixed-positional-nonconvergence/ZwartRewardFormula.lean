import ZwartActualWindowLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace ZwartFixed
noncomputable section
variable {Exc W : Type*} [MeasurableSpace Exc] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]

theorem actual_reward_ratio (ν : Measure Exc) [SFinite ν] (life : Exc→ℝ) (hLife : Measurable life)
    (ℓ : ℝ) (hℓ : 0≤ℓ) (win : Exc×ℝ→W) (hm : Measurable win)
    (hTop : meanDuration ν life≠⊤) (F : W→ᵇ ℝ) :
    (∫ w,F w ∂rootLaw ν life ℓ win) =
      (∫ e, ∫ t in Ico 0 (life e-ℓ), F (win (e,t)) ∂volume ∂ν) /
        (meanDuration ν life).toReal := by
  let A := allowedStarts life ℓ
  let ν' := (ν.prod volume).restrict A
  have hA : MeasurableSet A := allowed_measurable hLife ℓ
  have hfin : IsFiniteMeasure ν' := by
    refine ⟨?_⟩
    have hLe : (ν.prod volume) A ≤ meanDuration ν life := by
      rw [Measure.prod_apply hA]
      apply lintegral_mono
      intro e
      change volume (Ico 0 (life e-ℓ))≤ENNReal.ofReal (life e)
      rw [Real.volume_Ico,sub_zero]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ hℓ)
    change (ν.prod volume).restrict A Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hLe.trans_lt hTop.lt_top
  letI := hfin
  have hi : Integrable (fun y : Exc×ℝ => F (win y)) ν' := by
    apply Integrable.of_bound (F.continuous.measurable.comp hm).aestronglyMeasurable ‖F‖
    exact Filter.Eventually.of_forall (fun x => F.norm_coe_le_norm (win x))
  have hi' : Integrable (A.indicator (fun y : Exc×ℝ=>F (win y))) (ν.prod volume) :=
    (integrable_indicator_iff hA).mpr hi
  have he (e : Exc) : (∫ t, A.indicator (fun y=>F (win y)) (e,t) ∂volume) =
      ∫ t in Ico 0 (life e-ℓ), F (win (e,t)) := by
    have hiE : (fun t => A.indicator (fun y=>F (win y)) (e,t)) =
        (Ico 0 (life e-ℓ)).indicator (fun t=>F (win (e,t))) := by
      funext t
      by_cases ht : t∈Ico 0 (life e-ℓ)
      · exact (indicator_of_mem (show (e,t) ∈ A from ht) _).trans (indicator_of_mem ht (fun t : ℝ=>F (win (e,t)))).symm
      · exact (indicator_of_notMem (show (e,t) ∉ A from ht) _).trans (indicator_of_notMem ht (fun t : ℝ=>F (win (e,t)))).symm
    rw [hiE,integral_indicator measurableSet_Ico]
  unfold rootLaw rawRootLaw
  rw [integral_smul_measure,ENNReal.toReal_inv, integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  rw [← integral_indicator hA,integral_prod _ hi']
  simp_rw [he]
  rw [smul_eq_mul, div_eq_mul_inv,mul_comm]
end
end ZwartFixed
