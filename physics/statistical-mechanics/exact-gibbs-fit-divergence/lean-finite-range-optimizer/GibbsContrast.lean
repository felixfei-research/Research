import GibbsPressure
import Mathlib.Analysis.Normed.Module.FiniteDimension
open scoped BigOperators
open Filter Set
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (s t : E → V)
noncomputable def contrast (r : E → ℝ) (f : E → ℝ) :=
  sSup {u : ℝ | ∃ p, Flow s t p ∧ u = mean r f - mean p f}

theorem mean_mono_norm (p : E → ℝ) (hp : (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = 1)
    (f g : E → ℝ) : mean p f - mean p g ≤ ‖f-g‖ := by
  calc
    _ = ∑ e, p e * (f e - g e) := by simp [mean,mul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ e, p e * ‖f-g‖ := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (hp.1 e)
      have hh := (le_abs_self (f e - g e)).trans
        (show |f e - g e| ≤ ‖f-g‖ by simpa using norm_le_pi_norm (f-g) e)
      exact hh
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

theorem contrast_bounded (r : E → ℝ) (hr : Flow s t r) (f : E → ℝ) :
    BddAbove {u : ℝ | ∃ p, Flow s t p ∧ u = mean r f - mean p f} := by
  refine ⟨2*‖f‖, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have h1 := mean_mono_norm r ⟨hr.1,hr.2.1⟩ f 0
  have h2 := mean_mono_norm p ⟨hp.1,hp.2.1⟩ 0 f
  simp [mean] at h1 h2
  unfold mean
  linarith

theorem contrast_lower (r : E → ℝ) (hr : Flow s t r) (f p : E → ℝ)
    (hp : Flow s t p) : mean r f - mean p f ≤ contrast s t r f :=
  le_csSup (contrast_bounded s t r hr f) ⟨p,hp,rfl⟩

theorem contrast_diff (r : E → ℝ) (hr : Flow s t r) (f g : E → ℝ) :
    contrast s t r f ≤ contrast s t r g + 2*‖f-g‖ := by
  apply csSup_le
  · exact ⟨0, ⟨r,hr, (sub_self _).symm⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  have h1 := mean_mono_norm r ⟨hr.1,hr.2.1⟩ f g
  have h2 := mean_mono_norm p ⟨hp.1,hp.2.1⟩ g f
  rw [norm_sub_rev] at h2
  linarith [contrast_lower s t r hr g p hp]

theorem contrast_continuous (r : E → ℝ) (hr : Flow s t r) :
    Continuous (contrast s t r) := by
  apply (show LipschitzWith 2 (contrast s t r) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq, dist_eq_norm]
  norm_num
  apply abs_le.mpr
  have h1 := contrast_diff s t r hr f g
  have h2 := contrast_diff s t r hr g f
  rw [norm_sub_rev] at h2
  constructor <;> linarith

theorem pressure_plus_mean_ge_contrast (hs : Function.Surjective s) (r : E → ℝ)
    (hr : Flow s t r) (f : E → ℝ) :
    contrast s t r f ≤ pressure s t hs r hr f + mean r f := by
  apply csSup_le
  · exact ⟨0, ⟨r,hr, (sub_self _).symm⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  linarith [pressure_lower s t hs r hr f p hp]

theorem mean_smul (p : E → ℝ) (a : ℝ) (f : E → ℝ) :
    mean p (a • f) = a * mean p f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change p e * (a*f e) = a*(p e*f e)
  ring

theorem contrast_smul (r : E → ℝ) (hr : Flow s t r) (f : E → ℝ) {a : ℝ} (ha : 0 < a) :
    contrast s t r (a • f) = a * contrast s t r f := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ⟨r,hr, (sub_self _).symm⟩⟩
    rintro _ ⟨p,hp,rfl⟩
    simp only [mean_smul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (contrast_lower s t r hr f p hp) ha.le
  · rw [mul_comm]
    apply (le_div_iff₀ ha).mp
    apply csSup_le
    · exact ⟨0, ⟨r,hr, (sub_self _).symm⟩⟩
    rintro _ ⟨p,hp,rfl⟩
    apply (le_div_iff₀ ha).2
    simpa [mean_smul, mul_sub, mul_comm] using contrast_lower s t r hr (a • f) p hp

end GibbsFit
