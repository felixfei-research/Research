import AABPoissonCountPgfLaw
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1200000

def restrictedPoissonRate {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X) (S : Set X) : ℝ≥0 :=
  r*(ν S).toNNReal

def restrictedPoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) (S : Set X) : Measure (PoissonRectangleSample X) :=
  poissonRectangleLaw (restrictedPoissonRate r ν S) (normPoissonMeasure (ν.restrict S))

theorem restrictedPoissonLaw_probability {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] (S : Set X) (hS : ν S≠0) :
    IsProbabilityMeasure (restrictedPoissonLaw r ν S) := by
  haveI : IsProbabilityMeasure (normPoissonMeasure (ν.restrict S)) :=
    normPoissonMeasure_probability _ (by rwa [Measure.restrict_apply_univ])
  exact poissonRectangleLaw_probability _ _

theorem restrictedPoisson_scaled_integral {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] (S : Set X) (hS : ν S≠0) (f : X→ℝ) :
    (restrictedPoissonRate r ν S:ℝ) * (∫ x,f x ∂normPoissonMeasure (ν.restrict S)) =
      (r:ℝ)*∫ x in S,f x ∂ν := by
  have hv : (ν S).toReal≠0 := by simp [ENNReal.toReal_eq_zero_iff,hS,measure_ne_top]
  rw [normPoissonMeasure,Measure.restrict_apply_univ,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  unfold restrictedPoissonRate
  rw [NNReal.coe_mul]
  change (r:ℝ)*(ν S).toReal*((ν S).toReal⁻¹*(∫ x in S,f x ∂ν)) = _
  field_simp

theorem grouped_poisson_integrand_excess {X I J : Type*} [Fintype I] [Fintype J]
    (S : I→Set X) (hd : Set.PairwiseDisjoint Set.univ S) (U : J→Set X) (owner : J→I)
    (hsub : ∀ j,U j⊆S (owner j)) (z : J→ℝ) (x : X) :
    (∏ j : J, if x∈U j then z j else 1)-1 =
      ∑ i : I,(S i).indicator (fun y => (∏ j : J, if owner j=i ∧ y∈U j then z j else 1)-1) x := by
  by_cases hx : ∃ i,x∈S i
  · obtain ⟨i,hi⟩ := hx
    have hne (j : I) (hj : j≠i) : x∉S j :=
      fun H => Set.disjoint_left.mp (hd (Set.mem_univ _) (Set.mem_univ _) hj) H hi
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hi]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : owner j=i
      · simp [hj]
      · have H : x∉U j := fun hm => hne (owner j) hj (hsub j hm)
        simp [H]
    · intro j _ hj
      rw [Set.indicator_of_notMem (hne j hj)]
    · simp
  · have hS (i : I) : x∉S i := fun h => hx ⟨i,h⟩
    have hU (j : J) : x∉U j := fun h => hS _ (hsub j h)
    simp [Set.indicator_of_notMem,hS,hU]

theorem poisson_grouped_marked_count_marginal {X I : Type*} [MeasurableSpace X] [Fintype I]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (S : I→Set X) (hS : ∀ i,MeasurableSet (S i)) (hpos : ∀ i,ν (S i)≠0)
    (hd : Set.PairwiseDisjoint Set.univ S) (d : ℕ) (U : Fin d→Set X) (hU : ∀ j,MeasurableSet (U j))
    (owner : Fin d→I) (hsub : ∀ j,U j⊆S (owner j)) :
    (poissonRectangleLaw r ν).map (fun p j => poissonTapeCount (U j) p) =
      (Measure.pi (fun i => restrictedPoissonLaw r ν (S i))).map
        (fun p j => poissonTapeCount (U j) (p (owner j))) := by
  let μ := poissonRectangleLaw r ν
  let law (i : I) := restrictedPoissonLaw r ν (S i)
  let F (p : PoissonRectangleSample X) (j : Fin d) := poissonTapeCount (U j) p
  let G (p : I→PoissonRectangleSample X) (j : Fin d) := poissonTapeCount (U j) (p (owner j))
  haveI : IsProbabilityMeasure μ := poissonRectangleLaw_probability r ν
  haveI (i : I) : IsProbabilityMeasure (law i) := restrictedPoissonLaw_probability r ν _ (hpos i)
  have hF : Measurable F := measurable_pi_lambda _ (fun j => poissonTapeCount_measurable _ (hU j))
  have hG : Measurable G := measurable_pi_lambda _ (fun j =>
    (poissonTapeCount_measurable _ (hU j)).comp (measurable_pi_apply (owner j)))
  haveI : IsProbabilityMeasure (μ.map F) := ⟨by rw [Measure.map_apply hF MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  haveI : IsProbabilityMeasure ((Measure.pi law).map G) :=
    ⟨by rw [Measure.map_apply hG MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  change μ.map F = (Measure.pi law).map G
  apply count_vector_measure_pgf_unique
  intro z hz0 hz1
  have hm : Measurable (fun a : Fin d→ℕ => ∏ j,z j^a j) := measurable_of_countable _
  rw [integral_map hF.aemeasurable hm.aestronglyMeasurable,integral_map hG.aemeasurable hm.aestronglyMeasurable]
  let f (x : X) := ∏ j : Fin d, if x∈U j then z j else 1
  let V (i : I) (j : Fin d) : Set X := if owner j=i then U j else ∅
  let g (i : I) (x : X) := ∏ j : Fin d, if x∈V i j then z j else 1
  have hV (i j) : MeasurableSet (V i j) := by unfold V; split <;> simp [hU]
  have hgF (i) : Measurable (g i) := Finset.measurable_prod _ (fun j _ =>
    measurable_const.piecewise (hV i j) measurable_const)
  have hfF : Measurable f := Finset.measurable_prod _ (fun j _ =>
    measurable_const.piecewise (hU j) measurable_const)
  have hf0 (x) : 0≤f x := by apply Finset.prod_nonneg; intro j _; split <;> simp [(hz0 j).le]
  have hf1 (x) : f x≤1 := by
    apply Finset.prod_le_one <;> intro j _ <;> split <;> simp [(hz0 j).le,hz1 j]
  have hg0 (i x) : 0≤g i x := by
    apply Finset.prod_nonneg
    intro j _
    split <;> simp [(hz0 j).le]
  have hg1 (i x) : g i x≤1 := by
    apply Finset.prod_le_one <;> intro j _ <;> split <;> simp [(hz0 j).le,hz1 j]
  have hfac (p : I→PoissonRectangleSample X) :
      (∏ j : Fin d,z j^G p j) = ∏ i : I,poissonTapeProduct (g i) (p i) := by
    simp_rw [g,poissonTapeProduct_partition]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_eq_single (owner j)]
    · simp [V,G]
    · intro i _ hi
      have hh (s : PoissonRectangleSample X) : poissonTapeCount (∅ : Set X) s=0 := by simp [poissonTapeCount]
      simp [V,hi.symm,hh]
    · simp
  change (∫ p,∏ j,z j^F p j ∂μ) = ∫ p,∏ j,z j^G p j ∂Measure.pi law
  simp_rw [hfac]
  have hl : (fun p : PoissonRectangleSample X => ∏ j,z j^F p j) = poissonTapeProduct f := by
    funext p
    exact (poissonTapeProduct_partition U z p).symm
  rw [hl,poisson_marked_product_law r ν f hfF hf0 hf1]
  have hme (i : I) (p : I→PoissonRectangleSample X) := poissonTapeProduct (g i) (p i)
  have hid : iIndepFun (fun i (p : I→PoissonRectangleSample X) => poissonTapeProduct (g i) (p i))
      (Measure.pi law) := iIndepFun_pi (fun i => (poissonTapeProduct_measurable _ (hgF i)).aemeasurable)
  rw [hid.integral_fun_prod_eq_prod_integral
    (fun i => ((poissonTapeProduct_measurable _ (hgF i)).comp (measurable_pi_apply i)).aestronglyMeasurable)]
  have hI (i : I) : (∫ p : I→PoissonRectangleSample X, poissonTapeProduct (g i) (p i) ∂Measure.pi law) =
      Real.exp ((r:ℝ)*∫ x in S i,g i x-1 ∂ν) := by
    let ev (p : I→PoissonRectangleSample X) := p i
    have hp : MeasurePreserving ev (Measure.pi law) (law i) := measurePreserving_eval law i
    have HE : (∫ p : I→PoissonRectangleSample X,poissonTapeProduct (g i) (p i) ∂Measure.pi law) =
        ∫ p,poissonTapeProduct (g i) p ∂law i := by
      rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (poissonTapeProduct_measurable _ (hgF i)).aestronglyMeasurable]
    rw [HE]
    haveI : IsProbabilityMeasure (normPoissonMeasure (ν.restrict (S i))) :=
      normPoissonMeasure_probability _ (by simpa [Measure.restrict_apply_univ] using hpos i)
    change (∫ p,poissonTapeProduct (g i) p ∂poissonRectangleLaw (restrictedPoissonRate r ν (S i))
      (normPoissonMeasure (ν.restrict (S i))))=_
    rw [poisson_marked_product_law _ _ _ (hgF i) (hg0 i) (hg1 i)]
    have hgi : Integrable (g i) (normPoissonMeasure (ν.restrict (S i))) :=
      Integrable.of_bound (hgF i).aestronglyMeasurable 1
        (ae_of_all _ (fun x => by simpa [Real.norm_of_nonneg (hg0 i x)] using hg1 i x))
    have H : (∫ x,g i x ∂normPoissonMeasure (ν.restrict (S i)))-1 =
        ∫ x,g i x-1 ∂normPoissonMeasure (ν.restrict (S i)) := by
      rw [integral_sub hgi (integrable_const 1)]
      simp
    rw [H,restrictedPoisson_scaled_integral r ν _ (hpos i)]
  simp_rw [hI]
  rw [← Real.exp_sum,← Finset.mul_sum]
  congr 1
  have hfI : Integrable f ν := Integrable.of_bound hfF.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by simpa [Real.norm_of_nonneg (hf0 x)] using hf1 x))
  have hgI (i) : Integrable (g i) ν := Integrable.of_bound (hgF i).aestronglyMeasurable 1
    (ae_of_all _ (fun x => by simpa [Real.norm_of_nonneg (hg0 i x)] using hg1 i x))
  have he (x : X) : f x-1 = ∑ i : I,(S i).indicator (fun y => g i y-1) x := by
    have hh (i j x) : x∈V i j ↔ owner j=i ∧ x∈U j := by
      by_cases H : owner j=i <;> simp [V,H]
    simpa only [f,g,hh] using grouped_poisson_integrand_excess S hd U owner hsub z x
  have HH : (∫ x,f x ∂ν)-1 = ∫ x,f x-1 ∂ν := by
    rw [integral_sub hfI (integrable_const 1)]
    simp
  rw [HH]
  simp_rw [he]
  congr 1
  calc
    (∫ x, ∑ i : I,(S i).indicator (fun y => g i y-1) x ∂ν) =
      ∑ i : I, ∫ x,(S i).indicator (fun y => g i y-1) x ∂ν :=
      integral_finset_sum _ (fun i _ => ((hgI i).sub (integrable_const 1)).indicator (hS i))
    _ = _ := Finset.sum_congr rfl (fun i _ => integral_indicator (hS i))

#print axioms poisson_grouped_marked_count_marginal
end AABFluid
