import ASEP1DRelativeRankDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def pairIndicator (x y:ℤ) (η:ℤ→Bool):ℝ:=if η x=true∧η y=false then 1 else 0
theorem pairIndicator_eq (x y:ℤ):
    pairIndicator x y=(patternEvent {x} {y}).indicator (fun _=>1):=by
  funext η;unfold pairIndicator Set.indicator patternEvent
  simp
theorem pairIndicator_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x y:ℤ) (hxy:x≠y):
    Integrable (pairIndicator x y) (palmMeasure ρ hρ hρ1):=by
  letI:=palmMeasure_probability ρ hρ hρ1
  rw [pairIndicator_eq]
  exact (integrable_const _).indicator (patternEvent_measurable _ _ (by simpa using hxy.symm))
theorem pairIndicator_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x y:ℤ) (hxy:x≠y):
    (∫η,pairIndicator x y η ∂palmMeasure ρ hρ hρ1)=ρ*(1-ρ):=by
  letI:=palmMeasure_probability ρ hρ hρ1
  rw [pairIndicator_eq,integral_indicator (patternEvent_measurable _ _ (by simpa using hxy.symm)),integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,patternMass ρ hρ hρ1 _ _ (by simpa using hxy.symm)]
  simp [ENNReal.toReal_ofReal (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))]
theorem distinct_squeeze {x y:ℤ} (hx:x≠0) (hy:y≠0) (hxy:x≠y):squeeze x≠squeeze y:=
  fun h=>hxy (squeeze_injective_nonzero hx hy h)
theorem tagBetween_nonzero (z r:ℤ) (h:r∈Finset.Ioo (min 0 z) (max 0 z)):r≠0∧r≠z:=by
  rw [Finset.mem_Ioo] at h;omega
theorem tagDrift_term_eq (z:ℤ) (η:ℤ→Bool):
    (if η (squeeze z)=false then (relTagRankIncrement η z:ℝ) else 0)=
      (if 0<z then (1:ℝ) else -1)*∑r∈Finset.Ioo (min 0 z) (max 0 z),pairIndicator (squeeze r) (squeeze z) η:=by
  unfold relTagRankIncrement strictBetweenCount
  by_cases hg:η (squeeze z)=false
  · rw [if_pos hg]
    have he:((∑r∈Finset.Ioo (min 0 z) (max 0 z),occupationInt (palmOccupation η) r:ℤ):ℝ)=
        ∑r∈Finset.Ioo (min 0 z) (max 0 z),pairIndicator (squeeze r) (squeeze z) η:=by
      push_cast
      apply Finset.sum_congr rfl
      intro r hr
      have hn: r≠0:=(tagBetween_nonzero z r hr).1
      unfold occupationInt palmOccupation pairIndicator
      simp [hn,hg]
    split_ifs
    · simpa using he
    · push_cast at he ⊢;rw [he];ring
  · rw [if_neg hg]
    have he:(∑r∈Finset.Ioo (min 0 z) (max 0 z),pairIndicator (squeeze r) (squeeze z) η)=0:=by
      apply Finset.sum_eq_zero;intro r hr;simp [pairIndicator,hg]
    rw [he,mul_zero]
#print axioms pairIndicator_eq
#print axioms pairIndicator_integrable
#print axioms pairIndicator_mean
#print axioms distinct_squeeze
#print axioms tagBetween_nonzero
#print axioms tagDrift_term_eq
end
end ASEP1D
