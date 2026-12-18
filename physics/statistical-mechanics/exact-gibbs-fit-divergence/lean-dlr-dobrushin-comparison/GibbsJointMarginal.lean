import GibbsJointMeasure
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cp" => CompactlySupportedContinuousMap SpinPair ℝ
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem jointInfiniteHeatBath_probability (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (γ : Measure SpinPair) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (jointInfiniteHeatBath a b j γ) := by
  let f : Cp := ⟨⟨1,continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
  have he := jointInfiniteHeatBath_integral a b ha hb j γ f
  change (∫ _x, (1:ℝ) ∂jointInfiniteHeatBath a b j γ) =
    ∫ x, (∑ u, couplingCoinWeight a b j u x*1) ∂γ at he
  simp_rw [mul_one,couplingCoinWeight,jointCoin_total] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp (by simpa [measureReal_def] using he)⟩

theorem jointInfiniteHeatBath_cont_expect_left (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (γ : Measure SpinPair) [IsProbabilityMeasure γ]
    (f : Cc) :
    (∫ x,f x ∂(jointInfiniteHeatBath a b j γ).map Prod.fst) =
      ∫ x, generalPairHeatBathTest a ha j f x ∂γ.map Prod.fst := by
  let g : Cp := ⟨⟨f ∘ Prod.fst,f.continuous.comp continuous_fst⟩,HasCompactSupport.of_compactSpace _⟩
  have hh := jointInfiniteHeatBath_integral a b ha hb j γ g
  change (∫ x,f x.1 ∂jointInfiniteHeatBath a b j γ) =
    ∫ x,(∑ u, couplingCoinWeight a b j u x * f (update x.1 j u.1)) ∂γ at hh
  have hM (f : Cc) (m : Measure SpinPair) : (∫ x,f x ∂m.map Prod.fst) = ∫ x,f x.1 ∂m :=
    integral_map continuous_fst.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hM,hM,hh]
  apply integral_congr_ae
  filter_upwards with x
  rw [Fintype.sum_prod_type]
  simp_rw [couplingCoinWeight,← Finset.sum_mul,jointCoin_row,Fintype.sum_bool,wordCoin]
  rfl

theorem jointInfiniteHeatBath_cont_expect_right (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (γ : Measure SpinPair) [IsProbabilityMeasure γ]
    (f : Cc) :
    (∫ x,f x ∂(jointInfiniteHeatBath a b j γ).map Prod.snd) =
      ∫ x, generalPairHeatBathTest b hb j f x ∂γ.map Prod.snd := by
  let g : Cp := ⟨⟨f ∘ Prod.snd,f.continuous.comp continuous_snd⟩,HasCompactSupport.of_compactSpace _⟩
  have hh := jointInfiniteHeatBath_integral a b ha hb j γ g
  change (∫ x,f x.2 ∂jointInfiniteHeatBath a b j γ) =
    ∫ x,(∑ u, couplingCoinWeight a b j u x * f (update x.2 j u.2)) ∂γ at hh
  have hM (f : Cc) (m : Measure SpinPair) : (∫ x,f x ∂m.map Prod.snd) = ∫ x,f x.2 ∂m :=
    integral_map continuous_snd.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hM,hM,hh]
  apply integral_congr_ae
  filter_upwards with x
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [couplingCoinWeight,← Finset.sum_mul,jointCoin_column,Fintype.sum_bool,wordCoin]
  rfl

theorem jointInfiniteHeatBath_marginals (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (γ : Measure SpinPair) [IsProbabilityMeasure γ] (hγ : InfiniteCoupling μ ν γ)
    (hμ : pairHeatBathLaw a j μ=μ) (hν : pairHeatBathLaw b j ν=ν) :
    InfiniteCoupling μ ν (jointInfiniteHeatBath a b j γ) := by
  let κ := jointInfiniteHeatBath a b j γ
  letI : IsProbabilityMeasure κ := jointInfiniteHeatBath_probability a b ha hb j γ
  constructor
  · let A : FiniteMeasure Configuration := ⟨κ.map Prod.fst,inferInstance⟩
    let B : FiniteMeasure Configuration := ⟨μ,inferInstance⟩
    have hAB : A=B := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro f
      let g : Cc := ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
      change (∫ x,g x ∂κ.map Prod.fst) = ∫ x,g x ∂μ
      rw [jointInfiniteHeatBath_cont_expect_left a b ha hb j γ g, hγ.1,
        ← pairHeatBathLaw_test a ha j μ g,hμ]
    exact congrArg FiniteMeasure.toMeasure hAB
  · let A : FiniteMeasure Configuration := ⟨κ.map Prod.snd,inferInstance⟩
    let B : FiniteMeasure Configuration := ⟨ν,inferInstance⟩
    have hAB : A=B := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro f
      let g : Cc := ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
      change (∫ x,g x ∂κ.map Prod.snd) = ∫ x,g x ∂ν
      rw [jointInfiniteHeatBath_cont_expect_right a b ha hb j γ g, hγ.2,
        ← pairHeatBathLaw_test b hb j ν g,hν]
    exact congrArg FiniteMeasure.toMeasure hAB
#print axioms jointInfiniteHeatBath_marginals
end GibbsFit.Binary

