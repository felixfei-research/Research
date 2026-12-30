import ASEP1DMarkedSignedCost
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def signedWordFactor (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ):ℕ→ℕ
  | 0=>0
  | n+1=>1+(signedArrowAlphabet S p B).card*signedWordFactor S p B n
theorem signedWordCost_measurable (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (n:ℕ):
    Measurable (signedWordCost S p B F n):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    exact Finset.measurable_sum _ fun e he=>(markedArrowCost_measurable e.1 e.2 F hF).add (ih.comp (linePermutation_measurable (markedArrowPermutation e.1 e.2)))
theorem signedWordCost_bound (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (n:ℕ) (η:ℤ→Bool):
    signedWordCost S p B F n η≤((signedWordFactor S p B n*(signedArrowAlphabet S p B).card:ℕ):ℝ)*(2*C)^2:=by
  induction n generalizing η with
  | zero=>norm_num [signedWordCost,signedWordFactor]
  | succ n ih=>
    rw [signedWordCost,signedWordFactor]
    calc
      _≤∑e∈signedArrowAlphabet S p B,((2*C)^2+((signedWordFactor S p B n*(signedArrowAlphabet S p B).card:ℕ):ℝ)*(2*C)^2):=
        Finset.sum_le_sum fun e he=>add_le_add (markedArrowCost_bound _ _ F C hC _).2 (ih _)
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring
theorem signedWordCost_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (n:ℕ):
    Integrable (signedWordCost S p B F n) (palmMeasure ρ hρ hρ1):=by
  apply Integrable.of_bound (signedWordCost_measurable S p B F hF n).stronglyMeasurable.aestronglyMeasurable (((signedWordFactor S p B n*(signedArrowAlphabet S p B).card:ℕ):ℝ)*(2*C)^2)
  exact Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (signedWordCost_nonneg S p B F n η)];exact signedWordCost_bound S p B F C hC n η
theorem signedWordCost_integral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (n:ℕ):
    (∫η,signedWordCost S p B F n η ∂palmMeasure ρ hρ hρ1)=
      (signedWordFactor S p B n:ℝ)*∑e∈signedArrowAlphabet S p B,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hIc(e:ℤ×ℤ):Integrable (markedArrowCost e.1 e.2 F) μ:=Integrable.of_bound (markedArrowCost_measurable _ _ F hF).stronglyMeasurable.aestronglyMeasurable ((2*C)^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (markedArrowCost_bound _ _ F C hC η).1];exact (markedArrowCost_bound _ _ F C hC η).2)
  induction n with
  | zero=>simp [signedWordCost,signedWordFactor]
  | succ n ih=>
    have hI:=signedWordCost_integrable ρ hρ hρ1 S p B F hF C hC n
    have hP(e:ℤ×ℤ):MeasurePreserving (fun η:ℤ→Bool=>η ∘ markedArrowPermutation e.1 e.2) μ μ:=
      ⟨linePermutation_measurable _,linePermutation_preservesPalm ρ hρ hρ1 _⟩
    have hIp(e:ℤ×ℤ):Integrable (fun η=>signedWordCost S p B F n (η ∘ markedArrowPermutation e.1 e.2)) μ:=(hP e).integrable_comp_of_integrable hI
    have hEq(e:ℤ×ℤ):(∫η,signedWordCost S p B F n (η ∘ markedArrowPermutation e.1 e.2) ∂μ)=∫η,signedWordCost S p B F n η ∂μ:=by
      rw [←integral_map (hP e).measurable.aemeasurable (signedWordCost_measurable S p B F hF n).stronglyMeasurable.aestronglyMeasurable,(hP e).map_eq]
    simp only [signedWordCost,signedWordFactor]
    have hInt(e:ℤ×ℤ):Integrable (fun η=>markedArrowCost e.1 e.2 F η+signedWordCost S p B F n (η ∘ markedArrowPermutation e.1 e.2)) μ:=(hIc e).add (hIp e)
    rw [integral_finset_sum _ (fun e he=>hInt e)]
    have hAdd(e:ℤ×ℤ):(∫η,markedArrowCost e.1 e.2 F η+signedWordCost S p B F n (η ∘ markedArrowPermutation e.1 e.2) ∂μ)=
      (∫η,markedArrowCost e.1 e.2 F η ∂μ)+(∫η,signedWordCost S p B F n η ∂μ):=by rw [integral_add (hIc e) (hIp e),hEq]
    calc
      _=∑e∈signedArrowAlphabet S p B,((∫η,markedArrowCost e.1 e.2 F η ∂μ)+(∫η,signedWordCost S p B F n η ∂μ)):=Finset.sum_congr rfl fun e he=>hAdd e
      _=_:=by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        change (∑e∈signedArrowAlphabet S p B,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)+
          (signedArrowAlphabet S p B).card*(∫η,signedWordCost S p B F n η ∂palmMeasure ρ hρ hρ1)=_
        rw [ih]
        push_cast
        ring
#print axioms signedWordCost_measurable
#print axioms signedWordCost_bound
#print axioms signedWordCost_integrable
#print axioms signedWordCost_integral
end
end ASEP1D
