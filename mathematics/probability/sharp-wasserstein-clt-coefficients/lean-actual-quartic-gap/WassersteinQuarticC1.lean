import WassersteinQuarticChart

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace HermiteGap

theorem flow_profile_c1 (h : ℝ→ℝ) (hh : ContDiff ℝ 1 h) (R : ℝ)
    (h0 : ∀ x, R ≤ |x| → h x = 0) :
    Differentiable ℝ (flowProfile h) ∧ Continuous (deriv (flowProfile h)) := by
  have hd := hh.differentiable le_rfl
  have hd' := hh.continuous_deriv le_rfl
  have leftM : gaussianCDF (-R) ∈ Ioo (0:ℝ) 1 := by rw [← GaussianCDF_range]; exact ⟨_,rfl⟩
  have rightM : gaussianCDF R ∈ Ioo (0:ℝ) 1 := by rw [← GaussianCDF_range]; exact ⟨_,rfl⟩
  have ext (s : ℝ) (hs : s ∉ Ioo (0:ℝ) 1) :
      (flowProfile h) =ᶠ[𝓝 s] fun _ => 0 := by
    rcases le_or_gt s 0 with hl | hl
    · filter_upwards [Iio_mem_nhds (hl.trans_lt leftM.1)] with t ht
      exact flow_profile_zero_outside h R h0 (fun ht' => lt_asymm ht ht'.1)
    · have ht : 1 ≤ s := le_of_not_gt (fun r => hs ⟨hl,r⟩)
      filter_upwards [Ioi_mem_nhds (rightM.2.trans_le ht)] with t hw
      exact flow_profile_zero_outside h R h0 (fun ht' => lt_asymm hw ht'.2)
  constructor
  · intro s
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · exact (flow_profile_deriv_inside h hd hs).differentiableAt
    · exact ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (ext s hs)).differentiableAt
  · apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · have Eq : deriv (flowProfile h) =ᶠ[𝓝 s] derivativeChart h := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact (flow_profile_deriv_inside h hd ht).deriv
      have g := gaussInverse_continuousAt hs
      apply ContinuousAt.congr _ Eq.symm
      exact (hd'.continuousAt.comp g).sub (g.mul (hh.continuous.continuousAt.comp g))
    · have Eq := (ext s hs).deriv
      apply ContinuousAt.congr (f := fun _ : ℝ => (0:ℝ)) continuousAt_const
      filter_upwards [Eq.symm] with t ht
      simpa only [deriv_const] using ht

end HermiteGap
