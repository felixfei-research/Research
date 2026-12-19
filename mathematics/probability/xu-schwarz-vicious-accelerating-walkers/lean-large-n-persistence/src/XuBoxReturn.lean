import XuBoxControl
import XuTubeStability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
namespace XuLargeN

theorem scaled_box_return {δ a b : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1)
    (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ)
    (hξsmall : ∀ t ∈ Icc (0 : ℝ) 1, |ξ t| ≤ (1:ℝ)/512) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      |controlPosition δ a b t + tubePositionError δ ξ t| < 1) ∧
    |controlPosition δ a b 1 + tubePositionError δ ξ 1| ≤ (1:ℝ)/32 ∧
    |controlVelocity δ a b 1 + tubeVelocityError δ ξ 1| ≤ (1:ℝ)/32 := by
  have herr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    actual_tube_errors δ hd (1/512) (by norm_num) ξ hξ hξsmall t ht
  have hlast := herr 1 (by norm_num [mem_Icc])
  have hjets := control_phase_jets δ a b
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hp := controlPosition_abs_le hd.1 hd.2 ht.1 ht.2 ha hb
    have he := (herr t ht).2
    linarith [abs_add_le (controlPosition δ a b t) (tubePositionError δ ξ t)]
  · rw [hjets.2.2.1,zero_add]
    linarith [hlast.2]
  · rw [hjets.2.2.2,zero_add]
    linarith [hlast.1]

end XuLargeN
