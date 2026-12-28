import ASEPActualPalmLocalPairEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualBulkSpectatorDirectedPair {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Fin 4→ℂ):ℝ:=
  ∑m:ι→Bool,actualBernoulliProductWeight ρ m*
    actualBulkLocalDirectedPair ρ (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s c m))

def actualBulkSpectatorDirectedSquare {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Fin 4→ℂ):ℝ:=
  ∑m:ι→Bool,actualBernoulliProductWeight ρ m*
    actualBulkLocalDirectedSquare ρ 1 0 (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s c m))

theorem actualBulkSpectatorDirectedPairExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (V:Finset Site) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    let S:=(V.erase a).erase b
    let c:=actualSiteSpectatorCoefficients S a b g
    let c2:=actualSiteSpectatorCoefficients S a b (actualCylinderSquaredCoefficient ρ s V g)
    2*actualBulkSpectatorDirectedPair ρ s c=(actualBulkSpectatorDirectedMean ρ s c2).re-actualBulkSpectatorDirectedSquare ρ s c:=by
  dsimp only
  unfold actualBulkSpectatorDirectedPair actualBulkSpectatorDirectedSquare actualBulkSpectatorDirectedMean
  simp_rw [Complex.re_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h:=actualBulkLocalDirectedPairExact ρ
    (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b g) m))
    (actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b (actualCylinderSquaredCoefficient ρ s V g)) m))
    (actualBulkSpectatorSquaredEval ρ s hs hχ V a b hab g hG m)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linear_combination actualBernoulliProductWeight ρ m*h

def actualPalmTagSpectatorPair (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (j:TaggedShiftKind):ℝ:=
  let a:=squeezeSite (actualPalmDirection j)
  let S:=(actualPalmTagSupport V j).erase a
  ∑m:({z:Site//z∈S})→Bool,actualBernoulliProductWeight ρ m*
    actualVacancyLocalPair ρ (actualVacancySpectatorValue ρ s S a g m)
      (actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g) m)

def actualPalmTagSpectatorSquare (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (j:TaggedShiftKind):ℝ:=
  let a:=squeezeSite (actualPalmDirection j)
  let S:=(actualPalmTagSupport V j).erase a
  ∑m:({z:Site//z∈S})→Bool,actualBernoulliProductWeight ρ m*
    actualVacancyLocalDirectedSquare ρ (actualVacancySpectatorValue ρ s S a (actualPalmTaggedDifference j g) m)

theorem actualPalmTagSpectatorPairExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (j:TaggedShiftKind):
    2*actualPalmTagSpectatorPair ρ s V g j=
      (actualPalmTagDirectionMean ρ s V (actualCylinderSquaredCoefficient ρ s V g) j).re-
      actualPalmTagSpectatorSquare ρ s V g j:=by
  let a:=squeezeSite (actualPalmDirection j)
  let S:=(actualPalmTagSupport V j).erase a
  let G:=actualPalmTaggedDifference j g
  let G2:=actualPalmTaggedDifference j (actualCylinderSquaredCoefficient ρ s V g)
  have hm:actualPalmTagDirectionMean ρ s V (actualCylinderSquaredCoefficient ρ s V g) j=
      ∑m:({z:Site//z∈S})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        actualVacancyLocalMean ρ (actualVacancySpectatorValue ρ s S a G2 m):=by
    unfold actualPalmTagDirectionMean actualVacancySpectatorMean actualVacancySpectatorValue
    apply Finset.sum_congr
    · ext m;simp
    · intros;rfl
  rw [hm]
  change 2*(∑m:({z:Site//z∈S})→Bool,actualBernoulliProductWeight ρ m*
    actualVacancyLocalPair ρ (actualVacancySpectatorValue ρ s S a g m) (actualVacancySpectatorValue ρ s S a G m))=
    (∑m:({z:Site//z∈S})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        actualVacancyLocalMean ρ (actualVacancySpectatorValue ρ s S a G2 m)).re-
    (∑m:({z:Site//z∈S})→Bool,actualBernoulliProductWeight ρ m*
      actualVacancyLocalDirectedSquare ρ (actualVacancySpectatorValue ρ s S a G m))
  rw [Complex.re_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h:=actualVacancyLocalPairExact ρ (actualVacancySpectatorValue ρ s S a g m)
    (actualVacancySpectatorValue ρ s S a G m) (actualVacancySpectatorValue ρ s S a G2 m)
    (actualPalmTagCylinderPhysicalTriple ρ s hs hχ V g hG j m)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linear_combination actualBernoulliProductWeight ρ m*h

#print axioms actualBulkSpectatorDirectedPairExact
#print axioms actualPalmTagSpectatorPairExact
end
end ASEPTwoPin
