import GibbsConditionalUpdate
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary

theorem finiteConditionalTransition_real_eq (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (ha0 : a 0=0) (S : Finset ℤ) (i : S) (w : Outside S) (c d : Word S) :
    (finiteConditionalTransition a S i w c d).toReal =
      gibbsHeatBath (blockBoltzmann a S (joinBlock S (w,fun _=>false))) i d c := by
  classical
  unfold finiteConditionalTransition
  rw [ENNReal.toReal_sum (fun b _ => by split; exact ENNReal.ofReal_ne_top; exact ENNReal.zero_ne_top)]
  rw [gibbsHeatBath_coin _ (blockBoltzmann_pos _ _ _)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : update d i b=c
  · rw [if_pos hb,if_pos hb,ENNReal.toReal_ofReal (branchProbability_nonneg a i.val b _),
      blockBoltzmann_kernel_is_literal_spec a ha ha0,← joinBlock_putBlock]
    rfl
  · simp [hb]

theorem finiteConditionalTransition_ne_top (a : ℕ→ℝ) (S : Finset ℤ) (i : S)
    (w : Outside S) (c d : Word S) : finiteConditionalTransition a S i w c d ≠ ⊤ := by
  unfold finiteConditionalTransition
  exact ENNReal.sum_ne_top.mpr (fun b _ => by split; exact ENNReal.ofReal_ne_top; exact ENNReal.zero_ne_top)

theorem blockConditional_stationary_ae (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (ha0 : a 0=0)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (S : Finset ℤ)
    (hinv : ∀ z, pairHeatBathLaw a z ν=ν) :
    ∀ᵐ w ∂(ν.map (blockOutside S)), ∀ (i : S) (c : Word S),
      (∑ d, (blockConditional S ν w {d}).toReal *
        gibbsHeatBath (blockBoltzmann a S (joinBlock S (w,fun _=>false))) i d c) =
        (blockConditional S ν w {c}).toReal := by
  classical
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro c
  have hk (d : Word S) : Measurable (fun w : Outside S => blockConditional S ν w {d}) :=
    Kernel.measurable_coe _ (measurableSet_singleton d)
  have he := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ:=ν.map (blockOutside S)) (hk c)
    (Finset.measurable_sum _ (fun d _ => (finiteConditionalTransition_measurable a ha S i c d).mul (hk d)))
    (fun E hE _=>by
      rw [← blockHeatBath_condition_update_event a ha ν S i c E hE (hinv i.val)]
      rw [Measure.restrict_map (blockOutside_measurable S) hE,
        lintegral_map (hk c) (blockOutside_measurable S)]
      exact setLIntegral_preimage_condDistrib (μ:=ν) (blockOutside_measurable S)
        (blockInside_measurable S).aemeasurable (measurableSet_singleton c) hE)
  filter_upwards [he] with w hw
  letI : IsProbabilityMeasure (blockConditional S ν w) := by unfold blockConditional; infer_instance
  have hw' := congrArg ENNReal.toReal hw.symm
  rw [ENNReal.toReal_sum (fun d _ => ENNReal.mul_ne_top
    (finiteConditionalTransition_ne_top a S i w c d) (measure_ne_top _ _))] at hw'
  simp_rw [ENNReal.toReal_mul,finiteConditionalTransition_real_eq a ha ha0,mul_comm
    (gibbsHeatBath _ _ _ _)] at hw'
  exact hw'

theorem actual_multisite_DLR_conditional (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (ha0 : a 0=0)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (S : Finset ℤ)
    (hinv : ∀ z, pairHeatBathLaw a z ν=ν) :
    ∀ᵐ w ∂(ν.map (blockOutside S)), ∀ c : Word S,
      (blockConditional S ν w {c}).toReal =
        blockBoltzmann a S (joinBlock S (w,fun _=>false)) c := by
  filter_upwards [blockConditional_stationary_ae a ha ha0 ν S hinv] with w hw
  letI : IsProbabilityMeasure (blockConditional S ν w) := by unfold blockConditional; infer_instance
  let q := blockBoltzmann a S (joinBlock S (w,fun _=>false))
  let p (c : Word S) := (blockConditional S ν w {c}).toReal
  have hp : ∑ c,p c=1 := by
    unfold p
    rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
    have hmass : ∑ c : Word S, blockConditional S ν w {c}=1 := by
      have hL := lintegral_fintype (μ:=blockConditional S ν w) (fun _ : Word S=>1)
      simpa using hL.symm
    rw [hmass,ENNReal.toReal_one]
  have h := finite_heatBath_unique_invariant q p (blockBoltzmann_pos _ _ _)
    (blockBoltzmann_sum _ _ _) hp hw
  exact congrFun h
#print axioms actual_multisite_DLR_conditional
end GibbsFit.Binary

