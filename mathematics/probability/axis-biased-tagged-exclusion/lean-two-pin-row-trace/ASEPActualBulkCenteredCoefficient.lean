import ASEPActualBulkCenteredTwoSite
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualBulkBernoulliWeight (ρ:ℝ) (a:Bool):ℝ:=if a then ρ else 1-ρ
def actualBulkBasis (ρ s:ℝ) (i:Fin 4) (a b:Bool):ℝ:=
  if i=0 then 1 else if i=1 then actualBulkCentered ρ s a else if i=2 then actualBulkCentered ρ s b
  else actualBulkCentered ρ s a*actualBulkCentered ρ s b

def actualBulkWeightedInner (ρ:ℝ) (f g:Bool→Bool→ℝ):ℝ:=
  ∑ a:Bool,∑ b:Bool,actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*f a b*g a b

theorem actualBulkBasis_orthonormal (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (i j:Fin 4):
    actualBulkWeightedInner ρ (actualBulkBasis ρ s i) (actualBulkBasis ρ s j)=if i=j then 1 else 0:=by
  have hs0:s≠0:=ne_of_gt hs
  fin_cases i <;> fin_cases j <;>
    simp [actualBulkWeightedInner,actualBulkBernoulliWeight,actualBulkBasis,actualBulkCentered,actualBulkOccupancy] <;>
    field_simp <;> nlinarith [sq_nonneg ρ]

def actualBulkDirectedBond (ρ p q:ℝ) (f:Bool→Bool→ℝ) (a b:Bool):ℝ:=
  (p*actualBulkOccupancy a*(1-actualBulkOccupancy b)+q*actualBulkOccupancy b*(1-actualBulkOccupancy a))*(f b a-f a b)

def actualBulkBondMatrix (ρ s p q:ℝ) (i j:Fin 4):ℝ:=
  actualBulkWeightedInner ρ (actualBulkBasis ρ s i) (actualBulkDirectedBond ρ p q (actualBulkBasis ρ s j))

def actualBulkSkewBondMatrix (ρ s p q:ℝ) (i j:Fin 4):ℝ:=
  (actualBulkBondMatrix ρ s p q i j-actualBulkBondMatrix ρ s p q j i)/2

theorem actualBulkSkewBond_raising (ρ s p q:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)):
    actualBulkSkewBondMatrix ρ s p q 3 1=(p-q)*s/2∧
      actualBulkSkewBondMatrix ρ s p q 3 2=-(p-q)*s/2∧
      actualBulkSkewBondMatrix ρ s p q 1 3=-(p-q)*s/2∧
      actualBulkSkewBondMatrix ρ s p q 2 3=(p-q)*s/2:=by
  have hs0:s≠0:=ne_of_gt hs
  have h3:s^3=s*(ρ*(1-ρ)):=by rw [pow_succ,hχ];ring
  have h4:s^4=(ρ*(1-ρ))^2:=by rw [show s^4=(s^2)^2 by ring,hχ]
  have h31:actualBulkBondMatrix ρ s p q 3 1=(p-q)*s:=by
    simp [actualBulkBondMatrix,actualBulkWeightedInner,actualBulkBernoulliWeight,actualBulkBasis,actualBulkDirectedBond,actualBulkCentered,actualBulkOccupancy]
    field_simp
    linear_combination -(p-q)*(s^2+ρ*(1-ρ))*hχ
  have h32:actualBulkBondMatrix ρ s p q 3 2=-(p-q)*s:=by
    simp [actualBulkBondMatrix,actualBulkWeightedInner,actualBulkBernoulliWeight,actualBulkBasis,actualBulkDirectedBond,actualBulkCentered,actualBulkOccupancy]
    field_simp
    linear_combination (p-q)*(s^2+ρ*(1-ρ))*hχ
  have h13:actualBulkBondMatrix ρ s p q 1 3=0:=by
    simp [actualBulkBondMatrix,actualBulkWeightedInner,actualBulkBernoulliWeight,actualBulkBasis,actualBulkDirectedBond,actualBulkCentered,actualBulkOccupancy]
    ring
  have h23:actualBulkBondMatrix ρ s p q 2 3=0:=by
    simp [actualBulkBondMatrix,actualBulkWeightedInner,actualBulkBernoulliWeight,actualBulkBasis,actualBulkDirectedBond,actualBulkCentered,actualBulkOccupancy]
    ring
  simp [actualBulkSkewBondMatrix,h31,h32,h13,h23]
  constructor <;> ring

#print axioms actualBulkBasis_orthonormal
#print axioms actualBulkSkewBond_raising
end
end ASEPTwoPin
