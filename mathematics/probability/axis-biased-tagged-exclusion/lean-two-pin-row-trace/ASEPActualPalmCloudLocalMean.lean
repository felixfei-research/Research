import ASEPActualPalmSpectatorMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualSpectatorMaskEmpty (S:Finset Site):
    actualSpectatorMaskCloud S (fun _=>false)=∅:=by
  ext z
  rw [actualSpectatorMaskCloud_mem]
  simp

theorem actualBulkSpectatorSiteMeanExact (S:Finset Site) (a b:Site) (g:Finset Site→ℂ)
    (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)):
    actualBulkSpectatorDirectedMean ρ s (actualSiteSpectatorCoefficients S a b g)=
      (s:ℂ)*(g {b}-g {a}):=by
  rw [actualBulkSpectatorDirectedMeanExact ρ s hs hχ]
  simp [actualSiteSpectatorCoefficients,actualLocalCloud,actualSpectatorMaskEmpty]

def actualVacancySpectatorMean {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Bool→ℂ):ℂ:=
  ∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
    actualVacancyLocalMean ρ (actualVacancyLocalExpansion ρ s
      (actualVacancySpectatorSlice ρ s c a false) (actualVacancySpectatorSlice ρ s c a true))

theorem actualVacancySpectatorMeanExact {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:(ι→Bool)→Bool→ℂ):
    actualVacancySpectatorMean ρ s c=actualVacancyLocalEmpty ρ s (c (fun _=>false) false) (c (fun _=>false) true):=by
  unfold actualVacancySpectatorMean
  simp_rw [actualVacancyLocalMeanExact ρ s hs hχ]
  unfold actualVacancyLocalEmpty
  calc
    _=(1-(ρ:ℂ))*(∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*actualVacancySpectatorSlice ρ s c a false)-
      (s:ℂ)*(∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*actualVacancySpectatorSlice ρ s c a true):=by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl;intro a _;ring
    _=_:=by
      unfold actualVacancySpectatorSlice
      rw [actualBernoulliSpectatorCoefficientMean ρ s hs hχ (fun m=>c m false),
        actualBernoulliSpectatorCoefficientMean ρ s hs hχ (fun m=>c m true)]

theorem actualVacancySpectatorSiteMeanExact (S:Finset Site) (a:Site) (g:Finset Site→ℂ)
    (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)):
    actualVacancySpectatorMean ρ s (actualVacancySiteCoefficients S a g)=
      actualVacancyLocalEmpty ρ s (g ∅) (g {a}):=by
  rw [actualVacancySpectatorMeanExact ρ s hs hχ]
  simp [actualVacancySiteCoefficients,actualSpectatorMaskEmpty]

theorem actualPalmDirection_nonzero (j:TaggedShiftKind):actualPalmDirection j≠0:=by
  cases j <;> norm_num [actualPalmDirection]

theorem actualPalmSiteReverseLanding (j:TaggedShiftKind):
    actualPalmSiteEquiv j (squeezeSite (-actualPalmDirection j))=squeezeSite (actualPalmDirection j):=by
  rw [actualPalmSiteEquiv_exact]
  unfold actualPalmSqueezedSiteShift
  rw [unSqueeze_squeeze _ (neg_ne_zero.mpr (actualPalmDirection_nonzero j))]
  cases j <;> norm_num [physicalPalmSiteShift,actualPalmDirection]

theorem actualPalmTagSingletonDifference (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmTaggedDifference j g {squeezeSite (actualPalmDirection j)}=
      g {squeezeSite (-actualPalmDirection j)}-g {squeezeSite (actualPalmDirection j)}:=by
  rw [actualPalmTaggedDifferenceExact]
  unfold actualCloudPermutation
  rw [Finset.map_singleton]
  have h: (actualPalmSiteEquiv j).symm (squeezeSite (actualPalmDirection j))=squeezeSite (-actualPalmDirection j):=
    (Equiv.symm_apply_eq _).2 (actualPalmSiteReverseLanding j).symm
  exact congrArg (fun x=>g {x}-g {squeezeSite (actualPalmDirection j)}) h

theorem actualPalmTagEmptyDifference (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmTaggedDifference j g ∅=0:=by
  rw [actualPalmTaggedDifferenceExact]
  simp [actualCloudPermutation]

#print axioms actualBulkSpectatorSiteMeanExact
#print axioms actualVacancySpectatorSiteMeanExact
#print axioms actualPalmTagSingletonDifference
#print axioms actualPalmTagEmptyDifference
end
end ASEPTwoPin
