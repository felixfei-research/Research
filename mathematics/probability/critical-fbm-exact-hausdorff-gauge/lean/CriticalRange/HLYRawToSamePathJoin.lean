import CriticalRange.OriginalApertureLowerTail
import CriticalRange.HLYLiteralPathwiseBadVolumesR1

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace CriticalRange
namespace HLYRawToSamePathJoin
open HLYFrequencyLaw
noncomputable section

private theorem original_round_aperture_le_its_coordinate_box
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d))
    (t : PittSpectralSpace N) (R r : ℝ) (ω : Ω) :
    hlyLiteralAnchoredOccupation
      ((volume : Measure (PittSpectralSpace N)).restrict (Metric.ball t R))
      (fun ω z => x (ω,z)) t r ω ≤
    ((volume : Measure (PittSpectralSpace N)).restrict (Metric.ball t R))
      (HLYParameterSampling.anchoredBoxHit x t r ω) := by
  apply measure_mono
  intro z hz
  have h : ‖x (ω,z)-x (ω,t)‖ ≤ r := hz
  intro c
  have hc := PiLp.norm_apply_le (x (ω,z)-x (ω,t)) c
  simpa only [PiLp.sub_apply] using hc.trans h

/-- The archived round-event bound supplies the exact real box-event bound on the same path and anchor. -/
theorem actual_raw_open_aperture_supplies_box_tail
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] (hN : 0 < N) (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (hDim : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ (a u : ℝ), 0 < a ∧ 0 < u ∧ u ≤ 1/2 ∧
      ∀ (β : ℝ), 1 < β → β < 1/H →
        ∀ (t : PittSpectralSpace N) (L : ℝ) (m : ℕ), 1 ≤ L →
        4*(2:ℝ)^m*Real.log 8 ≤ (1/H-β)*L →
        let r := Real.exp (-L)
        let τ := a*(2:ℝ)^m*((1/H-β)*L)*r^d/8
        u^(2*((2:ℕ)^m))/4 ≤ P.real
          {ω | 4*τ ≤ HLYParameterSampling.originalClosedBoxApertureMass x t (r^β) r ω} := by
  obtain ⟨aRaw,b,hRawA,hb,hRaw⟩ :=
    HLYGammaZeroTail.hly_original_fbm_raw_aperture_lower_tail hN hd P x hx hH hH₁ hDim law
  let a := min aRaw b
  let u := a/(2*b)
  have ha : 0 < a := lt_min hRawA hb
  have haRaw : a ≤ aRaw := min_le_left _ _
  have hab : a ≤ b := min_le_right _ _
  have hB2 : 0 < 2*b := by positivity
  have hu : 0 < u := div_pos ha hB2
  have hu₂ : u ≤ 1/2 := by
    change a/(2*b) ≤ 1/2
    apply (div_le_iff₀ hB2).2
    linarith only [hab]
  have hRawBox : ∀ (β : ℝ), 1 < β → β < 1/H →
      ∀ (t : PittSpectralSpace N) (L : ℝ) (m : ℕ), 1 ≤ L →
      4*(2:ℝ)^m*Real.log 8 ≤ (1/H-β)*L →
      let r := Real.exp (-L)
      let τ := a*(2:ℝ)^m*((1/H-β)*L)*r^d/8
      u^(2*((2:ℕ)^m))/4 ≤ P.real
        {ω | 4*τ ≤ HLYParameterSampling.originalClosedBoxApertureMass x t (r^β) r ω} := by
    intro β _hβ₁ hβ t L m hL hGate r τ
    let ν := (volume : Measure (PittSpectralSpace N)).restrict (Metric.ball t (r^β))
    haveI : IsFiniteMeasure ν := ⟨by
      change ((volume : Measure (PittSpectralSpace N)).restrict (Metric.ball t (r^β))) univ < ∞
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    let T := aRaw*(2:ℝ)^m*((1/H-β)*L)*r^d/2
    let pRaw := (aRaw/(2*b))^(2*((2:ℕ)^m))/4
    let Raw := {ω | ENNReal.ofReal T ≤ hlyLiteralAnchoredOccupation ν
      (fun ω z => x (ω,z)) t r ω}
    let Box := {ω | 4*τ ≤ HLYParameterSampling.originalClosedBoxApertureMass x t (r^β) r ω}
    have h0 : ENNReal.ofReal pRaw ≤ P Raw := by
      have h := hRaw (β:=β) (L:=L) hβ t m hGate
      change ENNReal.ofReal pRaw ≤ P {ω | ENNReal.ofReal
          (aRaw*(↑((2:ℕ)^m):ℝ)*((1/H-β)*L)*r^d/2) ≤
        hlyLiteralAnchoredOccupation ν (fun ω z => x (ω,z)) t r ω} at h
      simpa only [Raw,T,Nat.cast_pow,Nat.cast_ofNat] using h
    have hDeltaL : 0 < (1/H-β)*L := mul_pos (sub_pos.mpr hβ) (zero_lt_one.trans_le hL)
    have hT : 4*τ ≤ T := by
      have hscale : 0 ≤ (2:ℝ)^m*((1/H-β)*L)*r^d/2 := by
        have hr : 0 < r := Real.exp_pos _
        positivity
      change 4*(a*(2:ℝ)^m*((1/H-β)*L)*r^d/8) ≤ aRaw*(2:ℝ)^m*((1/H-β)*L)*r^d/2
      convert mul_le_mul_of_nonneg_right haRaw hscale using 1 <;> ring
    have hSub : Raw ⊆ Box := by
      intro ω hω
      have hV : ENNReal.ofReal (4*τ) ≤ ν (HLYParameterSampling.anchoredBoxHit x t r ω) :=
        ((ENNReal.ofReal_le_ofReal hT).trans hω).trans
          (original_round_aperture_le_its_coordinate_box x t (r^β) r ω)
      change 4*τ ≤ (ν (HLYParameterSampling.anchoredBoxHit x t r ω)).toReal
      have hτ : 0 ≤ 4*τ := by
        dsimp only [τ]
        have hr : 0 < r := Real.exp_pos _
        positivity
      simpa only [ENNReal.toReal_ofReal hτ] using
        (ENNReal.toReal_mono (measure_ne_top _ _) hV)
    let p := u^(2*((2:ℕ)^m))/4
    have hp : p ≤ pRaw := by
      dsimp only [p,pRaw,u]
      apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right haRaw hB2.le) _
    have hP : ENNReal.ofReal p ≤ P Box :=
      ((ENNReal.ofReal_le_ofReal hp).trans h0).trans (measure_mono hSub)
    have hpn : 0 ≤ p := by dsimp only [p]; positivity
    change p ≤ (P Box).toReal
    simpa only [ENNReal.toReal_ofReal hpn] using
      (ENNReal.toReal_mono (measure_ne_top _ _) hP)
  exact ⟨a,u,ha,hu,hu₂,hRawBox⟩

/-- Under the actual jointly measurable isotropic fBM law in the critical
dimension, two fixed finite anchor measures see the eventual coarse and
fine miss-volume bounds on one common original path. No raw aperture
probability premise remains. The event is not asserted to be uniform
over all possible pairs of measures, and this is not the dyadic cover
or the all-Borel occupation identity. -/
theorem hly_actual_two_window_bad_anchor_volumes_from_original_law
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (hN : 0 < N) (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (hDim : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ (a u ζ β : ℝ) (J : ℕ),
      0 < a ∧ 0 < u ∧ u ≤ 1/2 ∧
      1 < ζ ∧ 1 < β ∧ β < 1/H ∧ 0 < J ∧
      (∀ k, k ≤ hlyOuterScale J k) ∧
      ∀ (ν_c ν_f : Measure (PittSpectralSpace N)) [IsFiniteMeasure ν_c] [IsFiniteMeasure ν_f],
        ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
          let M := hlyOuterScale J k
          ν_c {t | ω ∈ originalGeometricWindowMiss x t H a ζ β (hlyCoarseIndex M) k}
            ≤ ENNReal.ofReal (hlyCoarseBadFraction M)*ν_c univ ∧
          ν_f {t | ω ∈ originalGeometricWindowMiss x t H a ζ β (hlyFineIndex M) 0}
            ≤ ENNReal.ofReal (hlyFineBadFraction d M ζ)*ν_f univ := by
  obtain ⟨a,u,ha,hu,hu₂,hRaw⟩ :=
    actual_raw_open_aperture_supplies_box_tail hN hd P x hx hH hH₁ hDim law
  obtain ⟨ζ,β,J,hζ,hβ₁,hβ,hJ,hM,hBoth⟩ :=
    hly_actual_two_window_bad_anchor_volumes_of_raw hN P x hx hH hH₁ law ha hu hu₂ hRaw
  exact ⟨a,u,ζ,β,J,ha,hu,hu₂,hζ,hβ₁,hβ,hJ,hM,hBoth⟩

end
end HLYRawToSamePathJoin
end CriticalRange

#print axioms CriticalRange.HLYRawToSamePathJoin.actual_raw_open_aperture_supplies_box_tail
#print axioms CriticalRange.HLYRawToSamePathJoin.hly_actual_two_window_bad_anchor_volumes_from_original_law
