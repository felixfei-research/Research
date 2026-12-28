import ASEPActualPalmCylinderPairEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBulkSpectatorDirectedSquareHalf {ι:Type*} [Fintype ι] (ρ s:ℝ) (c:(ι→Bool)→Fin 4→ℂ):
    actualBulkSpectatorForm ρ s 1 0 c=(1/2:ℝ)*actualBulkSpectatorDirectedSquare ρ s c:=by
  unfold actualBulkSpectatorForm actualBulkSpectatorDirectedSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro m _;ring

theorem actualBulkSpectatorDirectedSquareNonneg {ι:Type*} [Fintype ι] (ρ s:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (c:(ι→Bool)→Fin 4→ℂ):0≤actualBulkSpectatorDirectedSquare ρ s c:=by
  unfold actualBulkSpectatorDirectedSquare actualBulkLocalDirectedSquare
  apply Finset.sum_nonneg;intro m _
  apply mul_nonneg
  · unfold actualBernoulliProductWeight
    apply Finset.prod_nonneg;intro i _;cases m i <;> simp [actualBulkBernoulliWeight,hρ,sub_nonneg.mpr hρ1]
  · apply Finset.sum_nonneg;intro a _
    apply Finset.sum_nonneg;intro b _
    have hsub:0≤1-ρ:=sub_nonneg.mpr hρ1
    cases a <;> cases b <;> simp [actualBulkBernoulliWeight,actualBulkOccupancy] <;> positivity

theorem actualPalmBulkSiteSquareNonneg (ρ s:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (V:Finset Site) (g:Finset Site→ℂ)
    (z x:Site):0≤actualPalmBulkDirectedSiteSquare ρ s V g z x:=by
  unfold actualPalmBulkDirectedSiteSquare
  split_ifs
  · exact le_rfl
  · exact actualBulkSpectatorDirectedSquareNonneg ρ s hρ hρ1 _

theorem actualPalmBulkSiteSquareCoefficient (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0) (x:Site):
    ENNReal.ofReal (actualPalmBulkDirectedSiteSquare ρ s V g z x)=
      if x=0 ∨ x= -z then 0 else (1/2:ℝ≥0∞)*(∑'n:ℕ,actualBondEnergy n g (squeezeSite x) (squeezeSite (x+z))):=by
  unfold actualPalmBulkDirectedSiteSquare
  split_ifs with h
  · simp
  · have hx:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    let a:=squeezeSite x
    let b:=squeezeSite (x+z)
    let S:=(V.erase a).erase b
    have hab:a≠b:=by
      intro he
      have he':x=x+z:=by simpa [a,b,unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    have ha:a∉S:=by simp [S]
    have hb:b∉S:=by simp [S]
    have hV:V⊆insert a (insert b S):=by
      intro y hy'
      by_cases h1:y=a
      · simp [h1]
      · by_cases h2:y=b
        · simp [h2]
        · simp [S,h1,h2,hy']
    have hG':∀B,¬B⊆insert a (insert b S)→g B=0:=fun B h=>hG B (fun h'=>h (h'.trans hV))
    let c:=actualSiteSpectatorCoefficients S a b g
    have he:=actualBulkFiniteSupportDirichlet S a b hab ha hb g hG' ρ s 1 0 hs hχ (by norm_num) (by norm_num)
    rw [actualBulkSpectatorDirectedSquareHalf,ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ))] at he
    have hhalf:ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞):=by norm_num [ENNReal.ofReal_div_of_pos]
    have hquarter:ENNReal.ofReal ((1+0)/4:ℝ)=(1/4:ℝ≥0∞):=by norm_num [ENNReal.ofReal_div_of_pos]
    rw [hhalf,hquarter] at he
    have hcancel:=congrArg (fun t:ℝ≥0∞=>2*t) he
    have h2:ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞):=by norm_num
    have h1: (2:ℝ≥0∞)*(1/2)=1:=by
      rw [←hhalf,←h2,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];norm_num
    have h4: (2:ℝ≥0∞)*(1/4)=1/2:=by
      rw [←hquarter,←hhalf,←h2,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];norm_num
    simpa only [←mul_assoc,h1,one_mul,h4] using hcancel

theorem actualPalmTagSpectatorSquareForm (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (j:TaggedShiftKind):
    actualPalmTagSpectatorSquare ρ s V g j=
      actualVacancySpectatorForm ρ s (actualVacancySiteCoefficients ((actualPalmTagSupport V j).erase (squeezeSite (actualPalmDirection j)))
        (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j g)):=by
  unfold actualPalmTagSpectatorSquare actualVacancySpectatorForm actualVacancyLocalDirectedSquare actualVacancySpectatorValue
  dsimp only
  apply Finset.sum_congr
  · ext m;simp
  · intros;rfl

theorem actualPalmNearestLandingDirection (i:Fin 4):actualNearestLanding i=squeezeSite (actualPalmDirection (actualNearestTagKind i)):=by
  fin_cases i <;> rfl

#print axioms actualPalmBulkSiteSquareNonneg
#print axioms actualPalmBulkSiteSquareCoefficient
#print axioms actualPalmTagSpectatorSquareForm
end
end ASEPTwoPin
