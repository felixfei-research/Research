import ASEPActualPalmCoefficientAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualCloudToggle (a:Site) (B:Finset Site):Finset Site:=
  if a∈B then B.erase a else insert a B

def actualVacancyDiagonal (ρ:ℝ) (a:Site) (B:Finset Site):ℂ:=
  if a∈B then (ρ:ℂ) else 1-(ρ:ℂ)

theorem actualVacancyBlockToggle (ρ:ℝ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualVacancyBlock ρ a g B=actualVacancyDiagonal ρ a B*g B-
      (Real.sqrt (ρ*(1-ρ)):ℂ)*g (actualCloudToggle a B):=by
  by_cases h:a∈B
  · rw [actualVacancyBlock_occ ρ a g B h]
    simp [actualVacancyDiagonal,actualCloudToggle,h]
  · rw [actualVacancyBlock_empty ρ a g B h]
    simp [actualVacancyDiagonal,actualCloudToggle,h]

theorem actualCloudToggleOther (a b:Site) (hab:a≠b) (B:Finset Site):
    b∈actualCloudToggle a B↔b∈B:=by
  unfold actualCloudToggle
  split_ifs <;> simp [hab.symm]

theorem actualCloudToggleMem (a:Site) (B:Finset Site):
    a∈actualCloudToggle a B↔a∉B:=by
  unfold actualCloudToggle
  split_ifs <;> simp_all

theorem actualCloudToggleComm (a b:Site) (hab:a≠b) (B:Finset Site):
    actualCloudToggle a (actualCloudToggle b B)=actualCloudToggle b (actualCloudToggle a B):=by
  ext x
  by_cases h1:x=a
  · subst x
    rw [actualCloudToggleMem,actualCloudToggleOther b a hab.symm,
      actualCloudToggleOther b a hab.symm,actualCloudToggleMem]
  · by_cases h2:x=b
    · subst x
      rw [actualCloudToggleOther a b hab,actualCloudToggleMem,
        actualCloudToggleMem,actualCloudToggleOther a b hab]
    · rw [actualCloudToggleOther a x (Ne.symm h1),actualCloudToggleOther b x (Ne.symm h2),
        actualCloudToggleOther b x (Ne.symm h2),actualCloudToggleOther a x (Ne.symm h1)]

theorem actualVacancyDiagonalOther (ρ:ℝ) (a b:Site) (hab:a≠b) (B:Finset Site):
    actualVacancyDiagonal ρ b (actualCloudToggle a B)=actualVacancyDiagonal ρ b B:=by
  unfold actualVacancyDiagonal
  simp [actualCloudToggleOther a b hab]

theorem actualVacancyBlockCommute (ρ:ℝ) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ):
    actualVacancyBlock ρ a (actualVacancyBlock ρ b g)=actualVacancyBlock ρ b (actualVacancyBlock ρ a g):=by
  funext B
  simp_rw [actualVacancyBlockToggle]
  rw [actualVacancyDiagonalOther ρ a b hab,actualVacancyDiagonalOther ρ b a hab.symm,
    actualCloudToggleComm a b hab]
  ring

theorem actualVacancyBlockSub (ρ:ℝ) (a:Site) (u v:Finset Site→ℂ):
    actualVacancyBlock ρ a (fun B=>u B-v B)=fun B=>actualVacancyBlock ρ a u B-actualVacancyBlock ρ a v B:=by
  funext B
  simp_rw [actualVacancyBlockToggle]
  ring

def actualOccupiedBlock (ρ:ℝ) (a:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>g B-actualVacancyBlock ρ a g B

theorem actualOccupiedVacancyCommute (ρ:ℝ) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ):
    actualOccupiedBlock ρ a (actualVacancyBlock ρ b g)=actualVacancyBlock ρ b (actualOccupiedBlock ρ a g):=by
  unfold actualOccupiedBlock
  rw [actualVacancyBlockSub,actualVacancyBlockCommute ρ a b hab]

#print axioms actualCloudToggleComm
#print axioms actualVacancyBlockCommute
#print axioms actualOccupiedVacancyCommute
end
end ASEPTwoPin
