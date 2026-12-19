import MZRawRangeNecessity
import Mathlib.MeasureTheory.Covering.OneDim

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem forward_average_bochner (f : ℝ → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun h : ℝ => h⁻¹ • (∫ s in t..t+h, f s)) (𝓝[>] (0:ℝ)) (𝓝 (f t)) := by
  have LDT := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hf
  filter_upwards [LDT] with t ht
  have hv := ht.comp t.tendsto_Icc_vitaliFamily_right
  have hshift : Tendsto (fun h : ℝ => t+h) (𝓝[>] (0:ℝ)) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hd : Continuous fun h : ℝ => t+h := continuous_const.add continuous_id
      simpa using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
      change 0 < h at hh
      exact lt_add_of_pos_right t hh
  refine (hv.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
  change 0 < h at hh
  have hle : t≤t+h := le_of_lt (lt_add_of_pos_right t hh)
  simp [Function.comp_def,average,intervalIntegral.integral_of_le hle,
    integral_Icc_eq_integral_Ioc,Real.volume_Icc,show t+h-t=h by ring,hh.le]

end MZFeedbackUnrestricted
