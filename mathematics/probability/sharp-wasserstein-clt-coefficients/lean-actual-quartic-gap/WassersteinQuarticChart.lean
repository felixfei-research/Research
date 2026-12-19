import WassersteinQuarticCutoff

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace HermiteGap

def densityChart (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (gaussInverse s) * h (gaussInverse s)

def derivativeChart (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv h (gaussInverse s) - gaussInverse s * h (gaussInverse s)

def flowProfile (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Ioo (0:ℝ) 1 then densityChart h s else 0

theorem flow_profile_value (h : ℝ → ℝ) (x : ℝ) :
    flowProfile h (gaussianCDF x) = gaussianPDFReal 0 1 x * h x := by
  have H : gaussianCDF x ∈ Ioo (0:ℝ) 1 := by rw [← GaussianCDF_range]; exact ⟨x,rfl⟩
  simp [flowProfile, H, densityChart, gaussInverse_left]

theorem flow_profile_deriv_inside (h : ℝ → ℝ) (hd : Differentiable ℝ h)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flowProfile h) (derivativeChart h s) s := by
  let z := gaussInverse s
  have hp := (gaussianPDFReal_pos 0 1 z (by norm_num)).ne'
  have hf := ((gaussian_pdf_deriv z).mul ((hd z).hasDerivAt)).comp s (gaussInverse_deriv hs)
  have H : HasDerivAt (densityChart h) (derivativeChart h s) s := by
    convert hf using 1
    change deriv h z - z*h z = ((-z*gaussianPDFReal 0 1 z)*h z+gaussianPDFReal 0 1 z*deriv h z)*
      (gaussianPDFReal 0 1 z)⁻¹
    field_simp
    <;> ring
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  simp [flowProfile,ht]

theorem flow_profile_deriv_at_coordinate (h : ℝ→ℝ) (hd : Differentiable ℝ h) (x : ℝ) :
    deriv (flowProfile h) (gaussianCDF x) = deriv h x - x*h x := by
  have H : gaussianCDF x ∈ Ioo (0:ℝ) 1 := by rw [← GaussianCDF_range]; exact ⟨x,rfl⟩
  rw [(flow_profile_deriv_inside h hd H).deriv]
  simp [derivativeChart,gaussInverse_left]

theorem flow_profile_zero_outside (h : ℝ→ℝ) (R : ℝ) (h0 : ∀ x, R ≤ |x| → h x = 0)
    {s : ℝ} (hs : s ∉ Ioo (gaussianCDF (-R)) (gaussianCDF R)) :
    flowProfile h s = 0 := by
  by_cases hh : s ∈ Ioo (0:ℝ) 1
  · have hCases : s ≤ gaussianCDF (-R) ∨ gaussianCDF R ≤ s := by
      by_cases hL : gaussianCDF (-R) < s
      · exact Or.inr (le_of_not_gt (fun hR => hs ⟨hL,hR⟩))
      · exact Or.inl (le_of_not_gt hL)
    have hx := gaussInverse_right hh
    have H : R ≤ |gaussInverse s| := by
      · rcases hCases with hL | hR
        · have H : gaussInverse s ≤ -R := gaussianCDF_strictMono.le_iff_le.mp (by rw [hx]; exact hL)
          linarith [neg_abs_le (gaussInverse s)]
        · exact (gaussianCDF_strictMono.le_iff_le.mp (by rw [hx]; exact hR)).trans (le_abs_self _)
    simp [flowProfile,hh,densityChart,h0 _ H]
  · simp [flowProfile,hh]

end HermiteGap
