import ASEP1DHeightTerminalEnvelope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem heightTerminalEnvelope_memLp (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (y:ℤ):
    MemLp (fun ω=>heightTerminalEnvelope ρ y (actualLabOccupation S ω t)) 2 (pathLaw S ρ hρ hρ1 p hp)∧
    (∫ω,(heightTerminalEnvelope ρ y (actualLabOccupation S ω t))^2∂pathLaw S ρ hρ hρ1 p hp)≤heightTerminalEnvelopeMomentBound ρ:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:=fun ω=>heightTerminalEnvelope ρ y (actualLabOccupation S ω t)
  have hA:Measurable A:=(heightTerminalEnvelope_measurable ρ y).comp (labOccupation_measurable S t)
  have hInt:(∫⁻ω,ENNReal.ofReal (A ω^2)∂μ)=∫⁻ω,heightTerminalEnvelopeSq ρ y (actualLabOccupation S ω t)∂μ:=by
    apply lintegral_congr_ae
    filter_upwards [heightTerminalEnvelope_finiteAE S hS hSym ρ hρ hρ1 p hp hpos t y] with ω h
    unfold A heightTerminalEnvelope
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h.ne]
  have hBound:=heightTerminalEnvelope_lintegral S hS hSym ρ hρ hρ1 p hp hpos t y
  have hL:MemLp A 2 μ:=by
    apply (memLp_two_iff_integrable_sq hA.stronglyMeasurable.aestronglyMeasurable).mpr
    refine ⟨(hA.pow_const 2).stronglyMeasurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have e:∀ω,‖A ω^2‖ₑ=ENNReal.ofReal (A ω^2):=by intro ω;rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [e,hInt]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hL,?_⟩
  change (∫ω,A ω^2∂μ)≤_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) (hA.pow_const 2).stronglyMeasurable.aestronglyMeasurable,hInt]
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  have hC:0≤heightTerminalEnvelopeMomentBound ρ:=tsum_nonneg fun _=>by positivity
  simpa [ENNReal.toReal_ofReal hC] using H
theorem heightTerminalEnvelope_spatialAE (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (y:ℤ):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀x:ℤ,
      |actualCenteredHeight S ρ p ω x t-actualCenteredHeight S ρ p ω y t|≤
        ρ/4*|(x:ℝ)-y|+heightTerminalEnvelope ρ y (actualLabOccupation S ω t):=by
  filter_upwards [heightTerminalEnvelope_finiteAE S hS hSym ρ hρ hρ1 p hp hpos t y,heightTerminalSpatialBoundAE S hS ρ hρ hρ1 p hp] with ω hFin hSpatial
  intro x
  let η:=actualLabOccupation S ω t
  let n:ℕ:=(x-y).natAbs
  let positive:Bool:=decide (y≤x)
  have hX:x=(if positive then y+(n:ℤ) else y-(n:ℤ)):=by
    unfold positive n
    by_cases h:y≤x
    · simp [h,Int.natCast_natAbs,abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [h,Int.natCast_natAbs,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  have hN:(n:ℝ)=|(x:ℝ)-y|:=by
    unfold n
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
  have H:=hSpatial t y n positive
  rw [←hX] at H
  rw [←hN,H]
  have hA:0≤heightTerminalEnvelope ρ y η:=Real.sqrt_nonneg _
  by_cases hBad:η∈heightTerminalBad ρ y n positive
  · have hDom:=heightTerminalEnvelope_dom ρ y η hFin n positive hBad
    have hB:=initialCenteredSum_bound ρ hρ hρ1 (heightTerminalInterval y n positive) η
    rw [heightTerminalInterval_card] at hB
    change |∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x|≤_
    exact (hB.trans hDom).trans (le_add_of_nonneg_left (by positivity))
  · have H:|∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x|≤ρ*(n:ℝ)/4:=le_of_not_gt hBad
    change |∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x|≤_
    linarith
#print axioms heightTerminalEnvelope_memLp
#print axioms heightTerminalEnvelope_spatialAE
end
end ASEP1D
