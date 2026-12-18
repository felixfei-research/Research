import GibbsUniqueness
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary

theorem generalCylinderTest_mismatch (S : Finset ℤ) (T : Set (S→Bool)) (x : SpinPair) :
    |generalCylinderTest S T x.1-generalCylinderTest S T x.2| ≤
      ∑ j ∈ S, siteMismatch j x := by
  classical
  by_cases h : ∀ j∈S,x.1 j=x.2 j
  · rw [generalCylinderTest_local S T x.1 x.2 h,sub_self,abs_zero]
    exact Finset.sum_nonneg (fun j _=>siteMismatch_nonneg j x)
  · push_neg at h
    obtain ⟨j,hj,hn⟩ := h
    have ht : 1 ≤ ∑ j ∈ S, siteMismatch j x := by
      have hh := Finset.single_le_sum (fun i _=>siteMismatch_nonneg i x) hj
      simpa [siteMismatch,hn] using hh
    refine (show |generalCylinderTest S T x.1-generalCylinderTest S T x.2|≤1 from ?_).trans ht
    change |(cylinder S T).indicator 1 x.1 - (cylinder S T).indicator 1 x.2|≤1
    unfold Set.indicator
    split <;> split <;> norm_num

theorem actual_infinite_Dobrushin_cylinder_comparison (a b : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|))
    (hθ : 2*(∑' r,|a r|)<1) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ j,pairHeatBathLaw a j μ=μ) (hν : ∀ j,pairHeatBathLaw b j ν=ν)
    (S : Finset ℤ) (T : Set (S→Bool)) (hT : MeasurableSet T) :
    |μ.real (cylinder S T)-ν.real (cylinder S T)| ≤
      S.card * ((∑' r,|a r-b r|)/(1-2*(∑' r,|a r|))) := by
  classical
  obtain ⟨γ,hγ,hc,hj⟩ := actual_infinite_Dobrushin_coupling a b ha hb hθ μ ν hμ hν
  letI := hγ
  let g := generalCylinderTest S T
  have hw : (∫ x : SpinPair,g x.1 ∂γ)=μ.real (cylinder S T) := calc
    _ = ∫ y,g y ∂γ.map Prod.fst := (integral_map continuous_fst.measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm
    _ = _ := by rw [hc.1]; exact generalCylinderTest_integral μ S T hT
  have hz : (∫ x : SpinPair,g x.2 ∂γ)=ν.real (cylinder S T) := calc
    _ = ∫ y,g y ∂γ.map Prod.snd := (integral_map continuous_snd.measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm
    _ = _ := by rw [hc.2]; exact generalCylinderTest_integral ν S T hT
  have h1 : Integrable (fun x : SpinPair=>g x.1) γ :=
    (g.continuous.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : SpinPair=>g x.2) γ :=
    (g.continuous.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hw,← hz,← integral_sub h1 h2]
  calc
    _ ≤ ∫ x, |g x.1-g x.2| ∂γ := by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
      (μ:=γ) (f:=fun x : SpinPair=>g x.1-g x.2))
    _ ≤ ∫ x,∑ j ∈ S, siteMismatch j x ∂γ :=
      integral_mono (h1.sub h2).abs (integrable_finset_sum _ (fun j _=>siteMismatch_integrable γ j))
        (generalCylinderTest_mismatch S T)
    _ = ∑ j ∈ S,mismatchExpectation γ j := integral_finset_sum _ (fun j _=>siteMismatch_integrable γ j)
    _ ≤ _ := by simpa using Finset.sum_le_sum (s:=S) (fun j _=>hj j)
#print axioms actual_infinite_Dobrushin_cylinder_comparison
end GibbsFit.Binary

