import ASEPActualPalmTaggedCylinderPhysicalEval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualBulkLocalDirectedPair (ρ:ℝ) (f:Bool→Bool→ℂ):ℝ:=
  ∑a:Bool,∑b:Bool,actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*
    actualBulkOccupancy a*(1-actualBulkOccupancy b)*(star (f a b)*(f b a-f a b)).re

theorem actualBulkLocalDirectedPairExact (ρ:ℝ) (f h:Bool→Bool→ℂ) (hh:∀a b,h a b=(‖f a b‖^2:ℝ)):
    2*actualBulkLocalDirectedPair ρ f=(actualBulkLocalDirectedMean ρ h).re-actualBulkLocalDirectedSquare ρ 1 0 f:=by
  unfold actualBulkLocalDirectedPair actualBulkLocalDirectedMean actualBulkLocalDirectedSquare
  simp_rw [Complex.re_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  rw [hh a b,hh b a]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,mul_zero,sub_zero,zero_add,mul_one,one_mul,zero_mul,add_zero]
  have H:=actualJumpNormSquaredIdentity (f a b) (f b a)
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im] at H
  linear_combination (actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*actualBulkOccupancy a*(1-actualBulkOccupancy b))*H

def actualVacancyLocalPair (ρ:ℝ) (u d:Bool→ℂ):ℝ:=
  ∑b:Bool,actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b)*(star (u b)*d b).re

def actualVacancyLocalDirectedSquare (ρ:ℝ) (d:Bool→ℂ):ℝ:=
  ∑b:Bool,actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b)*‖d b‖^2

theorem actualVacancyLocalPairExact (ρ:ℝ) (u d h:Bool→ℂ) (hh:∀b,h b=(‖u b+d b‖^2-‖u b‖^2:ℝ)):
    2*actualVacancyLocalPair ρ u d=(actualVacancyLocalMean ρ h).re-actualVacancyLocalDirectedSquare ρ d:=by
  unfold actualVacancyLocalPair actualVacancyLocalMean actualVacancyLocalDirectedSquare
  simp_rw [Complex.re_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hh b]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have H:=actualJumpNormSquaredIdentity (u b) (u b+d b)
  have hcancel:u b+d b-u b=d b:=by abel
  rw [hcancel] at H
  simp only [Complex.mul_re] at H
  linear_combination (actualBulkBernoulliWeight ρ b*(1-actualBulkOccupancy b))*H

#print axioms actualBulkLocalDirectedPairExact
#print axioms actualVacancyLocalPairExact
end
end ASEPTwoPin
