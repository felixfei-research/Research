import FBMOriginalWallClock

/-!
Transport the actual causal continuous modification to the independently
given original continuous normalized fBM. The exact rational path-law
is pushed along the explicit measurable extension, so the original
unit-wall event, not only finite-dimensional marginal laws, is
identified on the original reference space.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem reference_original_extension_ae (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    (fun ω (t : ℝ≥0) ↦ extendRational (fun q ↦ R.B (rationalTime q) ω) t) =ᵐ[ν]
      (fun ω (t : ℝ≥0) ↦ R.B (t : ℝ) ω) := by
  filter_upwards [R.continuous_nonnegative] with ω hCont
  funext t
  have hRat : Tendsto (fun n ↦ rationalTime (ratApprox t n)) atTop (𝓝[Ici 0] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ratApprox_tendsto t,?_⟩
    exact Eventually.of_forall fun n ↦ rationalTime_nonneg (ratApprox t n)
  have hLimit := (hCont (t : ℝ) t.2).tendsto.comp hRat
  exact hLimit.limsup_eq

theorem actual_modifiedOriginalProcess_reference_path_law
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    μ.map (fun ω (t : ℝ≥0) ↦ modifiedOriginalProcess μ G b H t ω) =
      ν.map (fun ω (t : ℝ≥0) ↦ R.B (t : ℝ) ω) := by
  let A (ω : Ω) (q : RationalClock) := originalRationalSample μ G b H q ω
  let B (ω : Ω') (q : RationalClock) := R.B (rationalTime q) ω
  let F (x : RationalClock → ℝ) (t : ℝ≥0) := extendRational x t
  have hA : Measurable A := measurable_pi_iff.mpr fun q ↦ measurable_originalRationalSample μ G b H q
  have hB : Measurable B := measurable_pi_iff.mpr fun q ↦ R.measurable_B (rationalTime q)
  have hF : Measurable F := measurable_pi_iff.mpr fun t ↦ measurable_extendRational t
  have hAB : μ.map A = ν.map B := originalRationalSample_reference_law μ ν G b H R
  change μ.map (F ∘ A) = _
  rw [← Measure.map_map hF hA,hAB,Measure.map_map hF hB]
  exact Measure.map_congr (reference_original_extension_ae ν H R)

def referenceOrdinaryUnitSurvival {H : PositiveHurst} (R : ContinuousOrdinaryFBM H ν) (T : ℝ) : ℝ :=
  (ν {ω | ∀ u ∈ Icc 0 T, R.B u ω ≤ 1}).toReal

theorem actual_originalUnitWall_eq_reference_measure
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) {T : ℝ} (hT : 0 < T) :
    μ (actualOriginalUnitWall μ G b H (Real.log T)) =
      ν {ω | ∀ u ∈ Icc 0 T, R.B u ω ≤ 1} := by
  let A (ω : Ω) (t : ℝ≥0) := modifiedOriginalProcess μ G b H t ω
  let B (ω : Ω') (t : ℝ≥0) := R.B (t : ℝ) ω
  let W : Set (ℝ≥0 → ℝ) := {x | wallCheck 0 T 1 (fun r ↦ x (nonnegativeOriginalClock r))}
  have hW : MeasurableSet W :=
    measurable_wallCheck 0 T 1 _ (fun r ↦ measurable_pi_apply (nonnegativeOriginalClock r))
  have hA : Measurable A := measurable_pi_iff.mpr fun t ↦ measurable_modifiedOriginalProcess μ G b H t
  have hB : Measurable B := measurable_pi_iff.mpr fun t ↦ R.measurable_B t
  have hLaw : μ.map A = ν.map B :=
    actual_modifiedOriginalProcess_reference_path_law μ ν G b H R
  have hMass := congrArg (fun M : Measure (ℝ≥0 → ℝ) ↦ M W) hLaw
  change (μ.map A) W = (ν.map B) W at hMass
  rw [Measure.map_apply hA hW,Measure.map_apply hB hW] at hMass
  have he : actualOriginalUnitWall μ G b H (Real.log T) = A ⁻¹' W := by
    unfold actualOriginalUnitWall
    rw [Real.exp_log hT]
    rfl
  rw [he,hMass]
  apply measure_congr
  filter_upwards [R.continuous_nonnegative] with ω hC
  apply propext
  let b (r : ℝ) := R.B (nonnegativeOriginalClock r : ℝ) ω
  have hb : EqOn b (fun r : ℝ ↦ R.B r ω) (Icc 0 T) := by
    intro r hr
    change R.B (max r 0) ω = R.B r ω
    rw [max_eq_left hr.1]
  have hBC : ContinuousOn b (Icc 0 T) := (hC.mono (fun _ hr ↦ hr.1)).congr hb
  change wallCheck 0 T 1 b ↔ ∀ r ∈ Icc 0 T, R.B r ω ≤ 1
  rw [wallCheck_iff_all hT.le hBC]
  exact forall_congr' fun r ↦ imp_congr_right fun hr ↦ by rw [hb hr]

#print axioms actual_modifiedOriginalProcess_reference_path_law
#print axioms actual_originalUnitWall_eq_reference_measure

end PositiveHurstFBM
