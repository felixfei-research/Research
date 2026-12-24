import CriticalRange.ActualDensePathFourierAnnihilation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The finite sine/cosine cylinder span is dense in the true real L²
of any finite measure on the actual compact continuous path space.
The proof uses triviality of the orthogonal complement, obtained by
the signed positive/negative measure determination argument. -/

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace CriticalRange
noncomputable section

variable {T X : Type*} [MetricSpace T]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace C(T,X)] [BorelSpace C(T,X)]
variable [CompactSpace T] [SecondCountableTopology T]
variable [CompleteSpace X] [SecondCountableTopology X]

/-- The real and imaginary components, as real path functions. -/
def densePathRealFourierPart (D : Set T) (I : Finset D)
    (L : (I → X) →L[ℝ] ℝ) (r : Bool) (f : C(T,X)) : ℝ :=
  if r then (densePathFourierCharacter D I L f).im else (densePathFourierCharacter D I L f).re

private theorem densePathRealFourierPart_measurable (D : Set T) (I : Finset D)
    (L : (I → X) →L[ℝ] ℝ) (r : Bool) : Measurable (densePathRealFourierPart D I L r) := by
  have h := densePathFourierCharacter_measurable D I L
  cases r
  · exact Complex.continuous_re.measurable.comp h
  · exact Complex.continuous_im.measurable.comp h

private theorem densePathRealFourierPart_memLp (μ : Measure C(T,X)) [IsFiniteMeasure μ]
    (D : Set T) (I : Finset D) (L : (I → X) →L[ℝ] ℝ) (r : Bool) :
    MemLp (densePathRealFourierPart D I L r) 2 μ := by
  refine MemLp.of_bound (densePathRealFourierPart_measurable D I L r).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun f => ?_
  have hn := densePathFourierCharacter_norm D I L f
  cases r
  · change ‖(densePathFourierCharacter D I L f).re‖ ≤ 1
    rw [Real.norm_eq_abs,← hn]
    exact Complex.abs_re_le_norm _
  · change ‖(densePathFourierCharacter D I L f).im‖ ≤ 1
    rw [Real.norm_eq_abs,← hn]
    exact Complex.abs_im_le_norm _

/-- The actual L² class of a real Fourier cylinder. -/
def densePathRealFourierLp (μ : Measure C(T,X)) [IsFiniteMeasure μ] (D : Set T)
    (I : Finset D) (L : (I → X) →L[ℝ] ℝ) (r : Bool) : Lp ℝ 2 μ :=
  (densePathRealFourierPart_memLp μ D I L r).toLp (densePathRealFourierPart D I L r)

theorem densePathRealFourierLp_ae_eq (μ : Measure C(T,X)) [IsFiniteMeasure μ] (D : Set T)
    (I : Finset D) (L : (I → X) →L[ℝ] ℝ) (r : Bool) :
    densePathRealFourierLp μ D I L r =ᵐ[μ] densePathRealFourierPart D I L r :=
  (densePathRealFourierPart_memLp μ D I L r).coeFn_toLp

def densePathRealFourierLpSpan (μ : Measure C(T,X)) [IsFiniteMeasure μ]
    (D : Set T) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.range (fun a : Σ I : Finset D, ((I → X) →L[ℝ] ℝ) × Bool =>
    densePathRealFourierLp μ D a.1 a.2.1 a.2.2))

theorem densePathRealFourierLp_mem_span (μ : Measure C(T,X)) [IsFiniteMeasure μ]
    (D : Set T) (I : Finset D) (L : (I → X) →L[ℝ] ℝ) (r : Bool) :
    densePathRealFourierLp μ D I L r ∈ densePathRealFourierLpSpan μ D :=
  Submodule.subset_span ⟨⟨I,(L,r)⟩,rfl⟩

private theorem densePathRealFourierLp_orthogonal_eq_bot (μ : Measure C(T,X))
    [IsFiniteMeasure μ] (D : Set T) (hDc : D.Countable) (hDd : Dense D) :
    (densePathRealFourierLpSpan μ D).orthogonal = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro u hu
  have huL : MemLp (u : C(T,X) → ℝ) 2 μ := Lp.memLp (u : Lp ℝ 2 μ)
  have hu1 : Integrable (u : C(T,X) → ℝ) μ := huL.integrable (by norm_num)
  have htest (I : Finset D) (L : (I → X) →L[ℝ] ℝ) (r : Bool) :
      (∫ f, densePathRealFourierPart D I L r f * u f ∂μ) = 0 := by
    let w := densePathRealFourierLp μ D I L r
    have hw : w ∈ densePathRealFourierLpSpan μ D := densePathRealFourierLp_mem_span μ D I L r
    have ho := ((densePathRealFourierLpSpan μ D).mem_orthogonal u).1 hu w hw
    change ⟪w,u⟫_ℝ = 0 at ho
    rw [L2.inner_def] at ho
    calc
      _ = ∫ f, ⟪w f,u f⟫_ℝ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [densePathRealFourierLp_ae_eq μ D I L r] with f hf
        change w f = densePathRealFourierPart D I L r f at hf
        rw [hf]
        simp [mul_comm]
      _ = 0 := ho
  have hzero (I : Finset D) (L : (I → X) →L[ℝ] ℝ) :
      (∫ f, densePathFourierCharacter D I L f * (u f : ℂ) ∂μ) = 0 := by
    let φ := densePathFourierCharacter D I L
    have hb : ∃ C₀ : ℝ, ∀ f : C(T,X), ‖φ f‖ ≤ C₀ :=
      ⟨1,fun f => (densePathFourierCharacter_norm D I L f).le⟩
    have hmeas : Measurable φ := densePathFourierCharacter_measurable D I L
    have hg : Integrable (fun f => φ f*(u f : ℂ)) μ :=
      hu1.ofReal.bdd_mul hmeas.aestronglyMeasurable hb
    apply Complex.ext
    · change (∫ f, φ f*(u f : ℂ) ∂μ).re = 0
      have h := (integral_re hg).symm
      change (∫ f, φ f*(u f : ℂ) ∂μ).re = ∫ f, (φ f*(u f : ℂ)).re ∂μ at h
      rw [h]
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        densePathRealFourierPart,φ,Bool.false_eq_true,if_false] using htest I L false
    · change (∫ f, φ f*(u f : ℂ) ∂μ).im = 0
      have h := (integral_im hg).symm
      change (∫ f, φ f*(u f : ℂ) ∂μ).im = ∫ f, (φ f*(u f : ℂ)).im ∂μ at h
      rw [h]
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
        densePathRealFourierPart,φ,if_true] using htest I L true
  have hae : (u : C(T,X) → ℝ) =ᵐ[μ] 0 := dense_fourier_annihilator_ae_zero D hDc hDd μ u hu1 hzero
  exact (Submodule.mem_bot ℝ).2 (Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 μ).symm))

/-- Genuine real L² density on the actual path law, with no supplied
approximation premise about the eventual Hausdorff mass functional. -/
theorem dense_path_real_fourier_lp_span (μ : Measure C(T,X)) [IsFiniteMeasure μ]
    (D : Set T) (hDc : D.Countable) (hDd : Dense D) :
    Dense ((densePathRealFourierLpSpan μ D : Submodule ℝ (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ)) := by
  let span := densePathRealFourierLpSpan μ D
  have horth : span.orthogonal = ⊥ := densePathRealFourierLp_orthogonal_eq_bot μ D hDc hDd
  have htop : span.topologicalClosure = ⊤ := by
    rw [← span.orthogonal_orthogonal_eq_closure,horth,Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]
  change closure (span : Set (Lp ℝ 2 μ)) = Set.univ
  rw [← Submodule.topologicalClosure_coe,htop,Submodule.top_coe]

end
end CriticalRange
