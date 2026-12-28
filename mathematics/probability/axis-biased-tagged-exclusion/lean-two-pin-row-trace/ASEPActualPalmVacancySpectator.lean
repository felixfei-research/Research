import ASEPActualPalmVacancyLocalPhysical
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1600000

def actualVacancySpectatorSlice {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Bool→ℂ) (a:ι→Bool) (b:Bool):ℂ:=
  ∑m:ι→Bool,c m b*(actualBernoulliProductBasis ρ s m a:ℂ)

def actualVacancySpectatorForm {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Bool→ℂ):ℝ:=
  ∑a:ι→Bool,actualBernoulliProductWeight ρ a*
    (∑ b:Bool,actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b)*
      ‖actualVacancyLocalExpansion ρ s (actualVacancySpectatorSlice ρ s c a false)
        (actualVacancySpectatorSlice ρ s c a true) b‖^2)

theorem actualVacancySpectatorFormExact {ι:Type*} [Fintype ι] (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (c:(ι→Bool)→Bool→ℂ):
    actualVacancySpectatorForm ρ s c=
      ∑m:ι→Bool,(‖actualVacancyLocalEmpty ρ s (c m false) (c m true)‖^2+
        ‖actualVacancyLocalOccupied ρ s (c m false) (c m true)‖^2):=by
  unfold actualVacancySpectatorForm
  simp_rw [actualVacancyPhysicalLocalSquare ρ s hs hχ]
  have hE (a:ι→Bool):actualVacancyLocalEmpty ρ s (actualVacancySpectatorSlice ρ s c a false) (actualVacancySpectatorSlice ρ s c a true)=
      ∑m:ι→Bool,actualVacancyLocalEmpty ρ s (c m false) (c m true)*(actualBernoulliProductBasis ρ s m a:ℂ):=by
    unfold actualVacancyLocalEmpty actualVacancySpectatorSlice
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro m _;ring
  have hO (a:ι→Bool):actualVacancyLocalOccupied ρ s (actualVacancySpectatorSlice ρ s c a false) (actualVacancySpectatorSlice ρ s c a true)=
      ∑m:ι→Bool,actualVacancyLocalOccupied ρ s (c m false) (c m true)*(actualBernoulliProductBasis ρ s m a:ℂ):=by
    unfold actualVacancyLocalOccupied actualVacancySpectatorSlice
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro m _;ring
  simp_rw [hE,hO,mul_add,Finset.sum_add_distrib]
  rw [actualBernoulliComplexParseval ρ s hs hχ,actualBernoulliComplexParseval ρ s hs hχ]

def actualVacancySiteCoefficients (S:Finset Site) (a:Site) (g:Finset Site→ℂ) (m:({z:Site//z∈S})→Bool) (b:Bool):ℂ:=
  if b then g (insert a (actualSpectatorMaskCloud S m)) else g (actualSpectatorMaskCloud S m)

theorem actualVacancySpectatorSiteExact (S:Finset Site) (a:Site) (ha:a∉S) (g:Finset Site→ℂ)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    actualVacancySpectatorForm ρ (Real.sqrt (ρ*(1-ρ))) (actualVacancySiteCoefficients S a g)=
      ∑B∈S.powerset,(‖actualVacancyBlock ρ a g B‖^2+‖actualVacancyBlock ρ a g (insert a B)‖^2):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))
  rw [actualVacancySpectatorFormExact ρ s hs hχ]
  have he: (∑m:({z:Site//z∈S})→Bool,(‖actualVacancyBlock ρ a g (actualSpectatorMaskCloud S m)‖^2+
      ‖actualVacancyBlock ρ a g (insert a (actualSpectatorMaskCloud S m))‖^2))=
      ∑B∈S.powerset,(‖actualVacancyBlock ρ a g B‖^2+‖actualVacancyBlock ρ a g (insert a B)‖^2):=by
    apply Finset.sum_bij (fun m _=>actualSpectatorMaskCloud S m)
    · intro m _;exact Finset.mem_powerset.2 (actualSpectatorMaskCloud_subset S m)
    · intro m _ k _ h
      apply (actualSpectatorCloudEquiv S).injective
      exact Subtype.ext h
    · intro B hB
      refine ⟨(actualSpectatorCloudEquiv S).symm ⟨B,Finset.mem_powerset.mp hB⟩,Finset.mem_univ _,?_⟩
      exact congrArg Subtype.val ((actualSpectatorCloudEquiv S).apply_symm_apply ⟨B,Finset.mem_powerset.mp hB⟩)
    · intros;rfl
  apply Eq.trans _ he
  -- The two Fintype instances have the same finite enumeration.
  apply Finset.sum_congr
  · ext m;simp
  · intro m _
    let B:=actualSpectatorMaskCloud S m
    have haB:a∉B:=fun h=>ha (actualSpectatorMaskCloud_subset S m h)
    rw [actualVacancyBlock_empty ρ a g B haB,actualVacancyBlock_occ ρ a g (insert a B) (Finset.mem_insert_self _ _),Finset.erase_insert haB]
    simp [actualVacancySiteCoefficients,actualVacancyLocalEmpty,actualVacancyLocalOccupied,s,B]

#print axioms actualVacancySpectatorSiteExact
end
end ASEPTwoPin
