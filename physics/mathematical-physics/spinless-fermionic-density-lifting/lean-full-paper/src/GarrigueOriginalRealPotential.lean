import GarriguePhysicalH1FormContinuity

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]
local notation "E" => (Fin (d+1)→ℝ)

theorem originalPotentialExponent_pos {p:ℝ} (hp:OriginalPotentialExponent d p) : 0<p := by
  rcases d with _|d
  · simp [OriginalPotentialExponent] at hp; positivity
  rcases d with _|d
  · simp [OriginalPotentialExponent] at hp; linarith
  · simp [OriginalPotentialExponent] at hp; rw [hp]; positivity

theorem original_realPotential_smoothBound (p:ℝ) (hp:OriginalPotentialExponent d p)
    (w wp wb:E→ℝ) (hw:Measurable w)
    (hwp:MemLp wp (ENNReal.ofReal p) volume) (hwb:MemLp wb ⊤ volume)
    (hdec:w=ᵐ[volume] fun x=>wp x+wb x) :
    ∃ C:ℝ≥0∞,C≠⊤ ∧ SmoothPotentialBound (H:=H) volume (fun x=>ENNReal.ofReal (w x)) C := by
  have hp0 := originalPotentialExponent_pos hp
  let g : E→ℝ≥0∞ := fun x=>‖hwp.aestronglyMeasurable.mk wp x‖ₑ
  have hg : Measurable g := hwp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.enorm
  have hgAE : ∀ᵐ x ∂volume,g x=‖wp x‖ₑ :=
    hwp.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx=>congrArg enorm hx
  have hgp : (∫⁻ x,g x^p)≠⊤ := by
    apply lt_top_iff_ne_top.mp
    rw [lintegral_congr_ae (hgAE.mono fun x hx=>congrArg (fun z:ℝ≥0∞=>z^p) hx)]
    have hP := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) ENNReal.ofReal_ne_top).mp hwp.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofReal hp0.le] using hP
  let B := eLpNormEssSup wb volume
  have hB : B≠⊤ := by
    have h := hwb.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h
    exact h.ne
  have hSum : ∀ᵐ x ∂volume,ENNReal.ofReal (w x)≤g x+B := by
    filter_upwards [hdec,hgAE,ae_le_eLpNormEssSup (f:=wb) (μ:=volume)] with x hx hxg hxb
    rw [hx,hxg]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (by rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      ((show ENNReal.ofReal (wb x)≤‖wb x‖ₑ from by
        rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hxb))
  exact potential_smoothBound_Lp_plus_Linf p hp _ g (ENNReal.measurable_ofReal.comp hw) hg hgp B hB hSum

#print axioms originalPotentialExponent_pos
#print axioms original_realPotential_smoothBound
end GarrigueFull
