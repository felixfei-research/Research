import ASEPActualPinPermutationCovariance
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualVacancyBlock (ρ:ℝ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  (1-(ρ:ℂ))*g B -
  (Real.sqrt (ρ*(1-ρ)):ℂ)*(actualPinCreation a g B+pinSlice a g B) -
  (1-2*(ρ:ℂ))*actualPinCreation a (pinSlice a g) B

theorem actualVacancyBlock_occ (ρ:ℝ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site) (h:a∈B):
    actualVacancyBlock ρ a g B=(ρ:ℂ)*g B-(Real.sqrt (ρ*(1-ρ)):ℂ)*g (B.erase a):=by
  rw [actualVacancyBlock,actualNumberProjection,if_pos h]
  simp [actualPinCreation,pinSlice,h]
  ring

theorem actualVacancyBlock_empty (ρ:ℝ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site) (h:a∉B):
    actualVacancyBlock ρ a g B=(1-(ρ:ℂ))*g B-(Real.sqrt (ρ*(1-ρ)):ℂ)*g (insert a B):=by
  rw [actualVacancyBlock,actualNumberProjection,if_neg h]
  simp [actualPinCreation,pinSlice,h]

theorem actualVacancyBlock_idempotent (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualVacancyBlock ρ a (actualVacancyBlock ρ a g) B=actualVacancyBlock ρ a g B:=by
  have hr:0≤ρ*(1-ρ):=mul_nonneg hρ (by linarith)
  have he:((Real.sqrt (ρ*(1-ρ)):ℝ):ℂ)^2=(ρ:ℂ)*(1-(ρ:ℂ)):=by
    exact_mod_cast Real.sq_sqrt hr
  by_cases h:a∈B
  · rw [actualVacancyBlock_occ ρ a _ B h,actualVacancyBlock_occ ρ a g B h,
      actualVacancyBlock_empty ρ a g (B.erase a) (Finset.notMem_erase _ _),Finset.insert_erase h]
    linear_combination (g B)*he
  · rw [actualVacancyBlock_empty ρ a _ B h,actualVacancyBlock_empty ρ a g B h,
      actualVacancyBlock_occ ρ a g (insert a B) (Finset.mem_insert_self _ _),Finset.erase_insert h]
    linear_combination (g B)*he
#print axioms actualVacancyBlock_occ
#print axioms actualVacancyBlock_empty
#print axioms actualVacancyBlock_idempotent
end
end ASEPTwoPin
