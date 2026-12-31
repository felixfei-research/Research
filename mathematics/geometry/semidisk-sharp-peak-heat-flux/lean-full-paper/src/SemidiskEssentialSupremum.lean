import SemidiskPhysicalSharpAttainment
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem nonneg_essentialSup_AE {g:Point→ℝ} {μ:Measure Point}
    (hg:∀ᵐ p ∂μ,0≤g p) (hfinite:eLpNormEssSup g μ≠⊤):
    ∀ᵐ p ∂μ,g p≤(eLpNormEssSup g μ).toReal := by
  filter_upwards [hg,ae_le_eLpNormEssSup (f:=g) (μ:=μ)] with p hp h
  have H:=ENNReal.toReal_mono hfinite h
  rwa [toReal_enorm,Real.norm_eq_abs,abs_of_nonneg hp] at H

theorem nonneg_essentialSup_le {g:Point→ℝ} {μ:Measure Point} {B:ℝ}
    (hg:∀ᵐ p ∂μ,0≤g p) (hB:∀ᵐ p ∂μ,g p≤B):
    eLpNormEssSup g μ≤ENNReal.ofReal B := by
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hg,hB] with p hp h
  simpa [Real.norm_eq_abs,abs_of_nonneg hp] using h

theorem actual_flux_norm_div {g:Point→ℝ} {μ:Measure Point} {s:ℝ} (hs:0<s):
    (eLpNormEssSup (fun p=>g p/s) μ).toReal=(eLpNorm g ⊤ μ).toReal/s := by
  have H:eLpNormEssSup (fun p=>g p/s) μ=eLpNormEssSup (s⁻¹•g) μ:=by
    congr 1
    funext p
    change g p/s=s⁻¹*g p
    ring
  rw [H,eLpNormEssSup_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),eLpNorm_exponent_top]
  ring

theorem positive_cap_essentialSup_iff {g:Point→ℝ} {μ:Measure Point} {B:ℝ}
    (hBpos:0<B) (hg:∀ᵐ p ∂μ,0≤g p) (hB:∀ᵐ p ∂μ,g p≤B):
    (eLpNormEssSup g μ).toReal=B ↔ IsLeast {L:ℝ|∀ᵐ p ∂μ,g p≤L} B := by
  have hLE:=nonneg_essentialSup_le hg hB
  have hfinite:eLpNormEssSup g μ≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLE
  have hAE:=nonneg_essentialSup_AE hg hfinite
  constructor
  · intro H
    refine ⟨hB,?_⟩
    intro L hL
    change (∀ᵐ p ∂μ,g p≤L) at hL
    have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (nonneg_essentialSup_le hg hL)
    rw [H,ENNReal.toReal_ofReal'] at HH
    by_cases h0:0≤L
    · rwa [max_eq_left h0] at HH
    · rw [max_eq_right (le_of_not_ge h0)] at HH
      linarith
  · intro H
    have Hlower:=H.2 (show ∀ᵐ p ∂μ,g p≤(eLpNormEssSup g μ).toReal from hAE)
    have Hupper:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hLE
    rw [ENNReal.toReal_ofReal hBpos.le] at Hupper
    exact le_antisymm Hupper Hlower

#print axioms nonneg_essentialSup_AE
#print axioms nonneg_essentialSup_le
#print axioms actual_flux_norm_div
#print axioms positive_cap_essentialSup_iff
end SemidiskPhysical
