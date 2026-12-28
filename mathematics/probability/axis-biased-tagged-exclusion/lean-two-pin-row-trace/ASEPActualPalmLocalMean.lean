import ASEPActualPalmCylinderEnergyComparison
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualBulkLocalDirectedMean (ρ:ℝ) (f:Bool→Bool→ℂ):ℂ:=
  ∑ a:Bool,∑ b:Bool,(actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*
    actualBulkOccupancy a*(1-actualBulkOccupancy b):ℝ)*(f b a-f a b)

theorem actualBulkLocalDirectedMeanExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:Fin 4→ℂ):
    actualBulkLocalDirectedMean ρ (actualBulkComplexBasisExpansion ρ s c)=(s:ℂ)*(c 2-c 1):=by
  have hs0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hχc:(s:ℂ)^2=(ρ:ℂ)*(1-(ρ:ℂ)):=by exact_mod_cast hχ
  simp [actualBulkLocalDirectedMean,actualBulkBernoulliWeight,actualBulkOccupancy,actualBulkComplexBasisExpansion,
    Fin.sum_univ_four,actualBulkBasis,actualBulkCentered]
  push_cast
  field_simp
  linear_combination (s:ℂ)*(c 1-c 2)*hχc

def actualVacancyLocalMean (ρ:ℝ) (f:Bool→ℂ):ℂ:=
  ∑ b:Bool,(actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b):ℝ)*f b

theorem actualVacancyLocalMeanExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (x y:ℂ):
    actualVacancyLocalMean ρ (actualVacancyLocalExpansion ρ s x y)=actualVacancyLocalEmpty ρ s x y:=by
  have hs0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hχc:(s:ℂ)^2=(ρ:ℂ)*(1-(ρ:ℂ)):=by exact_mod_cast hχ
  simp [actualVacancyLocalMean,actualVacancyLocalExpansion,actualVacancyLocalEmpty,actualBulkBernoulliWeight,
    actualBulkOccupancy,actualBulkCentered]
  push_cast
  field_simp
  linear_combination y*hχc

#print axioms actualBulkLocalDirectedMeanExact
#print axioms actualVacancyLocalMeanExact
end
end ASEPTwoPin
