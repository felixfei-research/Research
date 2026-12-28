import ASEPActualSymmetricCoefficientComparison
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualBulkComplexBasisExpansion (ρ s:ℝ) (c:Fin 4→ℂ) (a b:Bool):ℂ:=
  ∑ i:Fin 4,c i*(actualBulkBasis ρ s i a b:ℂ)

def actualBulkLocalExchangeSquare (ρ:ℝ) (f:Bool→Bool→ℂ):ℝ:=
  ∑ a:Bool,∑ b:Bool,actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*
    ‖f b a-f a b‖^2

def actualBulkLocalDirectedSquare (ρ p q:ℝ) (f:Bool→Bool→ℂ):ℝ:=
  ∑ a:Bool,∑ b:Bool,actualBulkBernoulliWeight ρ a*actualBulkBernoulliWeight ρ b*
    (p*actualBulkOccupancy a*(1-actualBulkOccupancy b)+q*actualBulkOccupancy b*(1-actualBulkOccupancy a))*
    ‖f b a-f a b‖^2

theorem actualBulkLocalDirectedSquare_eq (ρ p q:ℝ) (f:Bool→Bool→ℂ):
    actualBulkLocalDirectedSquare ρ p q f=(p+q)/2*actualBulkLocalExchangeSquare ρ f:=by
  simp [actualBulkLocalDirectedSquare,actualBulkLocalExchangeSquare,actualBulkBernoulliWeight,actualBulkOccupancy,norm_sub_rev (f true false) (f false true)]
  ring

theorem actualBulkComplexBasisExchange (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:Fin 4→ℂ):
    actualBulkLocalExchangeSquare ρ (actualBulkComplexBasisExpansion ρ s c)=2*‖c 1-c 2‖^2:=by
  have hs0:s≠0:=ne_of_gt hs
  have hdiff:actualBulkComplexBasisExpansion ρ s c true false-actualBulkComplexBasisExpansion ρ s c false true=
      (c 1-c 2)/(s:ℂ):=by
    simp [actualBulkComplexBasisExpansion,Fin.sum_univ_four,actualBulkBasis,actualBulkCentered,actualBulkOccupancy]
    push_cast
    field_simp
    ring
  unfold actualBulkLocalExchangeSquare
  simp only [Fintype.sum_bool,sub_self,norm_zero,zero_pow (by decide:2≠0),mul_zero,zero_add,add_zero,actualBulkBernoulliWeight,if_true,if_false]
  rw [norm_sub_rev (actualBulkComplexBasisExpansion ρ s c false true) (actualBulkComplexBasisExpansion ρ s c true false),hdiff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have he:ρ*(1-ρ)* (‖c 1-c 2‖/s)^2=‖c 1-c 2‖^2:=by
    rw [←hχ]
    field_simp
  have he':(1-ρ)*ρ*(‖c 1-c 2‖/s)^2=‖c 1-c 2‖^2:=by rw [mul_comm (1-ρ) ρ,he]
  simp only [Bool.false_eq_true,if_false]
  rw [he,he']
  ring

theorem actualBulkLocalSymmetricCoefficientExact (ρ s p q:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c:Fin 4→ℂ):
    (1/2:ℝ)*actualBulkLocalDirectedSquare ρ p q (actualBulkComplexBasisExpansion ρ s c)=
      (p+q)/4*(2*‖c 1-c 2‖^2):=by
  rw [actualBulkLocalDirectedSquare_eq,actualBulkComplexBasisExchange ρ s hs hχ c]
  ring

#print axioms actualBulkLocalDirectedSquare_eq
#print axioms actualBulkLocalSymmetricCoefficientExact
end
end ASEPTwoPin
