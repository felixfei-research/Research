import GibbsJoinBlock
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary

noncomputable def branchProbability (a : ℕ→ℝ) (z : ℤ) (b : Bool) (x : Configuration) : ℝ :=
  wordCoin (generalPairKernel a z x) b

theorem branchProbability_nonneg (a : ℕ→ℝ) (z : ℤ) (b : Bool) (x : Configuration) :
    0 ≤ branchProbability a z b x := by
  cases b
  · exact sub_nonneg.mpr (logistic_lt_one _).le
  · exact (logistic_pos _).le

theorem branchProbability_continuous (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (z : ℤ) (b : Bool) :
    Continuous (branchProbability a z b) := by
  cases b
  · exact continuous_const.sub (generalPairKernel_continuous a ha z)
  · exact generalPairKernel_continuous a ha z
noncomputable def finiteConditionalTransition (a : ℕ→ℝ) (S : Finset ℤ) (i : S)
    (w : Outside S) (c d : Word S) : ℝ≥0∞ :=
  ∑ b : Bool, if update d i b=c then ENNReal.ofReal (branchProbability a i.val b (joinBlock S (w,d))) else 0

theorem finiteConditionalTransition_measurable (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (S : Finset ℤ) (i : S) (c d : Word S) :
    Measurable (fun w => finiteConditionalTransition a S i w c d) := by
  classical
  unfold finiteConditionalTransition
  apply Finset.measurable_sum
  intro b _
  split
  · exact (branchProbability_continuous a ha i.val b).measurable.comp
      ((joinBlock_continuous S).measurable.comp (measurable_id.prodMk measurable_const)) |>.ennreal_ofReal
  · exact measurable_const

theorem blockHeatBath_condition_update_event (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (S : Finset ℤ) (i : S)
    (c : Word S) (E : Set (Outside S)) (hE : MeasurableSet E)
    (hinv : pairHeatBathLaw a i.val ν = ν) :
    ν ((blockOutside S ⁻¹' E) ∩ (blockInside S ⁻¹' {c})) =
      ∫⁻ w in E, (∑ d, finiteConditionalTransition a S i w c d * blockConditional S ν w {d}) ∂(ν.map (blockOutside S)) := by
  classical
  have hp (b : Bool) : Measurable (fun x=>ENNReal.ofReal (branchProbability a i.val b x)) :=
    (branchProbability_continuous a ha i.val b).measurable.ennreal_ofReal
  let Event := (blockOutside S ⁻¹' E) ∩ (blockInside S ⁻¹' {c})
  have hEvent : MeasurableSet Event :=
    ((blockOutside_measurable S) hE).inter ((blockInside_measurable S) (measurableSet_singleton c))
  let f (b : Bool) (x : Configuration) : ℝ≥0∞ :=
    ((fun x : Configuration=>update x i.val b) ⁻¹' Event).indicator
      (fun y=>ENNReal.ofReal (branchProbability a i.val b y)) x
  have hf (b : Bool) : Measurable (f b) :=
    (hp b).indicator ((configuration_update_continuous _ _).measurable hEvent)
  have hL : ν Event = ∑ b : Bool, ∫⁻ x, f b x ∂ν := by
    conv_lhs => rw [← hinv]
    unfold pairHeatBathLaw
    rw [Measure.add_apply,Measure.map_apply (configuration_update_continuous _ _).measurable hEvent,
      Measure.map_apply (configuration_update_continuous _ _).measurable hEvent]
    rw [withDensity_apply _ ((configuration_update_continuous _ _).measurable hEvent),
      withDensity_apply _ ((configuration_update_continuous _ _).measurable hEvent)]
    rw [Fintype.sum_bool]
    unfold f branchProbability
    rw [lintegral_indicator ((configuration_update_continuous _ _).measurable hEvent),
      lintegral_indicator ((configuration_update_continuous _ _).measurable hEvent)]
    rfl
  change ν Event = _
  rw [hL]
  simp_rw [lintegral_joinBlock_conditional S ν _ (hf _)]
  have hf' (b : Bool) : Measurable (fun w : Outside S =>
    ∑ d, f b (joinBlock S (w,d))*blockConditional S ν w {d}) :=
    Finset.measurable_sum _ (fun d _ =>
      ((hf b).comp ((joinBlock_continuous S).measurable.comp (measurable_id.prodMk measurable_const))).mul
        (Kernel.measurable_coe _ (measurableSet_singleton d)))
  rw [← lintegral_finset_sum _ (fun b _ => hf' b)]
  rw [← lintegral_indicator hE]
  apply lintegral_congr
  intro w
  rw [Finset.sum_comm]
  unfold Set.indicator finiteConditionalTransition
  by_cases hw : w∈E
  · simp only [hw,if_true,← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hOut : blockOutside S (joinBlock S (w,d))=w := by
      funext j
      simp [blockOutside,joinBlock,j.property]
    have hIn : blockInside S (joinBlock S (w,d))=d := by
      funext j
      simp [blockInside,joinBlock,j.property]
    by_cases hd : update d i b=c
    · simp [f,Event,Set.indicator,blockInside_update,blockOutside_update,hOut,hIn,hw,hd]
    · simp [f,Event,Set.indicator,blockInside_update,blockOutside_update,hOut,hIn,hw,hd]
  · simp only [hw,if_false]
    apply Finset.sum_eq_zero
    intro d _
    apply Finset.sum_eq_zero
    intro b _
    have hOut : blockOutside S (joinBlock S (w,d))=w := by
      funext j
      simp [blockOutside,joinBlock,j.property]
    simp [f,Event,Set.indicator,blockOutside_update,hOut,hw]

#print axioms blockHeatBath_condition_update_event
end GibbsFit.Binary

