import HardyCanonicalPath
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open MeasureTheory Set
open scoped ENNReal
namespace HardyCanonical

noncomputable def heatDensity (d : ℕ) (s : ℝ) (w : Space d) : ℝ :=
  (4*Real.pi*s) ^ (-(d:ℝ)/2) * Real.exp (-‖w‖^2/(4*s))

noncomputable def heatLaw (d : ℕ) (s : ℝ) : Measure (Space d) :=
  volume.withDensity (fun w => ENNReal.ofReal (heatDensity d s w))

def CommonWienerLaw {d : ℕ} (μ : Measure (WienerPath d)) : Prop :=
  (∀ᵐ ω ∂μ, ω 0 = 0) ∧
    ∀ s : ℝ, 0 < s → μ.map (fun ω => ω s) = heatLaw d s

theorem time_slice_same_path {d : ℕ} (μ : Measure (WienerPath d))
    (hW : CommonWienerLaw μ) (a : ℝ) (z : Space d) {s : ℝ} (hs : 0 < s) :
    (∫⁻ ω, ENNReal.ofReal (a^2) * inverseSquare (displacement z ω s) ∂μ) =
      ∫⁻ w, ENNReal.ofReal (a^2) * inverseSquare (z+w) ∂heatLaw d s := by
  have hEval : Measurable (fun ω : WienerPath d => ω s) :=
    (continuous_id.eval continuous_const).measurable
  have hpot : Measurable (fun w : Space d => ENNReal.ofReal (a^2) * inverseSquare (z+w)) :=
    ((inverseSquare_measurable d).comp (measurable_const.add measurable_id)).const_mul _
  rw [← hW.2 s hs, lintegral_map hpot hEval]
  rfl

theorem firstMean_actual_heatlaw {d : ℕ} (μ : Measure (WienerPath d)) [SFinite μ]
    (hW : CommonWienerLaw μ) (a t : ℝ) (z : Space d)
    (hfin : ∀ᵐ ω ∂μ, exposure a t z ω < ⊤) :
    firstMean μ a t z =
      (∫⁻ s, if s ∈ Ioc 0 t then ∫⁻ w, ENNReal.ofReal (a^2) * inverseSquare (z+w)
        ∂heatLaw d s else 0).toReal := by
  rw [canonical_first_tonelli μ a t z hfin]
  congr 1
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc 0 t
  · rw [if_pos hs, if_pos hs, time_slice_same_path μ hW a z hs.1]
  · rw [if_neg hs, if_neg hs]

end HardyCanonical

namespace HardyCanonical

noncomputable def physicalHeatMoment {d : ℕ} (z : Space d) (s : ℝ) : ℝ :=
  ∫ w, 1/‖z+w‖^2 ∂heatLaw d s

theorem firstMean_actual_real_heat_average {d : ℕ} (μ : Measure (WienerPath d)) [SFinite μ]
    [NoAtoms (volume : Measure (Space d))]
    (hW : CommonWienerLaw μ) (a t : ℝ) (z : Space d)
    (hfin : ∀ᵐ ω ∂μ, exposure a t z ω < ⊤)
    (hi : ∀ s ∈ Ioc (0:ℝ) t, Integrable (fun w => 1/‖z+w‖^2) (heatLaw d s))
    (htime : IntegrableOn (physicalHeatMoment z) (Ioc (0:ℝ) t)) :
    firstMean μ a t z = a^2 * ∫ s in Ioc (0:ℝ) t, physicalHeatMoment z s := by
  have hQ s (hs : s ∈ Ioc (0:ℝ) t) :
      (∫⁻ w, ENNReal.ofReal (a^2) * inverseSquare (z+w) ∂heatLaw d s) =
        ENNReal.ofReal (a^2 * physicalHeatMoment z s) := by
    unfold physicalHeatMoment
    rw [← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal ((hi s hs).const_mul (a^2))
      (Filter.Eventually.of_forall fun w => by positivity)]
    apply lintegral_congr_ae
    letI : NoAtoms (heatLaw d s) := by unfold heatLaw; infer_instance
    have hn := (countable_singleton (-z)).ae_notMem (heatLaw d s)
    filter_upwards [hn] with w hw
    have hw0 : z+w ≠ 0 := by
      intro he
      apply hw
      apply Set.mem_singleton_iff.2
      calc
        w = (z+w)-z := by abel
        _ = -z := by rw [he,zero_sub]
    have hPos : 0 < ‖z+w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    rw [ENNReal.ofReal_mul (sq_nonneg a)]
    congr 1
    unfold inverseSquare
    rw [one_div]
    exact (ENNReal.ofReal_inv_of_pos hPos).symm
  have hE : (fun s => if s ∈ Ioc (0:ℝ) t then
        ∫⁻ w, ENNReal.ofReal (a^2) * inverseSquare (z+w) ∂heatLaw d s else 0)
      = (Ioc (0:ℝ) t).indicator (fun s => ENNReal.ofReal (a^2 * physicalHeatMoment z s)) := by
    funext s
    by_cases hs : s ∈ Ioc (0:ℝ) t
    · simpa only [if_pos hs,indicator_of_mem hs] using hQ s hs
    · rw [if_neg hs,indicator_of_notMem hs]
  rw [firstMean_actual_heatlaw μ hW a t z hfin, hE, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (htime.const_mul (a^2))
      (Filter.Eventually.of_forall fun s => mul_nonneg (sq_nonneg _) (integral_nonneg fun w => by positivity))]
  have hnon : 0 ≤ (∫ s in Ioc (0:ℝ) t, a^2 * physicalHeatMoment z s) :=
    integral_nonneg fun s => mul_nonneg (sq_nonneg _) (integral_nonneg fun w => by positivity)
  rw [ENNReal.toReal_ofReal hnon, integral_const_mul]

end HardyCanonical
