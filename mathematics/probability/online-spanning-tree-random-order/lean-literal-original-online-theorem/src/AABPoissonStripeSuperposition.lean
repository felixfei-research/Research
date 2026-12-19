import AABPoissonPhysicalLogIntensity
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem poisson_superpose_count_marginal {X I : Type*} [MeasurableSpace X] [Fintype I]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (a : I → ℝ≥0) (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (d : ℕ) (U : Fin d → Set X) (hU : ∀ j,MeasurableSet (U j))
    (V : I → Fin d → Set X) (hV : ∀ i j,MeasurableSet (V i j))
    (he : ∀ z : Fin d→ℝ,
      (r:ℝ) * ((∫ x,∏ j,if x∈U j then z j else 1 ∂ν)-1) =
        ∑ i,(a i:ℝ)*((∫ x,∏ j,@ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1 ∂μ i)-1)) :
    (poissonRectangleLaw r ν).map (fun p j => poissonTapeCount (U j) p) =
      (Measure.pi (fun i => poissonRectangleLaw (a i) (μ i))).map
        (fun p j => ∑ i,poissonTapeCount (V i j) (p i)) := by
  let P := poissonRectangleLaw r ν
  let Q (i : I) := poissonRectangleLaw (a i) (μ i)
  let F (p : PoissonRectangleSample X) (j : Fin d) := poissonTapeCount (U j) p
  let G (p : I→PoissonRectangleSample X) (j : Fin d) := ∑ i,poissonTapeCount (V i j) (p i)
  haveI : IsProbabilityMeasure P := poissonRectangleLaw_probability _ _
  haveI (i : I) : IsProbabilityMeasure (Q i) := poissonRectangleLaw_probability _ _
  have hF : Measurable F := measurable_pi_lambda _ (fun j => poissonTapeCount_measurable _ (hU j))
  have hG : Measurable G := measurable_pi_lambda _ (fun j =>
    Finset.measurable_sum _ (fun i _ => (poissonTapeCount_measurable _ (hV i j)).comp (measurable_pi_apply i)))
  haveI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  haveI : IsProbabilityMeasure ((Measure.pi Q).map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  change P.map F = (Measure.pi Q).map G
  apply count_vector_measure_pgf_unique
  intro z hz0 hz1
  have hm : Measurable (fun a : Fin d→ℕ => ∏ j,z j^a j) := measurable_of_countable _
  rw [integral_map hF.aemeasurable hm.aestronglyMeasurable,
    integral_map hG.aemeasurable hm.aestronglyMeasurable]
  let f (x : X) := ∏ j : Fin d, if x∈U j then z j else 1
  let g (i : I) (x : X) := ∏ j : Fin d, @ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1
  have hfm : Measurable f := Finset.measurable_prod _ (fun j _ =>
    measurable_const.piecewise (hU j) measurable_const)
  have hgm (i : I) : Measurable (g i) := Finset.measurable_prod _ (fun j _ =>
    measurable_const.piecewise (hV i j) measurable_const)
  have hf0 (x) : 0≤f x := by apply Finset.prod_nonneg; intro j _; split <;> simp [(hz0 j).le]
  have hf1 (x) : f x≤1 := by apply Finset.prod_le_one <;> intro j _ <;> split <;> simp [(hz0 j).le,hz1 j]
  have hg0 (i x) : 0≤g i x := by apply Finset.prod_nonneg; intro j _; split <;> simp [(hz0 j).le]
  have hg1 (i x) : g i x≤1 := by
    apply Finset.prod_le_one <;> intro j _ <;> split <;> simp [(hz0 j).le,hz1 j]
  have hfac (p : I→PoissonRectangleSample X) :
      (∏ j : Fin d,z j^G p j) = ∏ i : I,poissonTapeProduct (g i) (p i) := by
    simp_rw [g,poissonTapeProduct_partition]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl (fun j _ => by simp [G,Finset.prod_pow_eq_pow_sum])
  change (∫ p,∏ j,z j^F p j ∂P) = ∫ p,∏ j,z j^G p j ∂Measure.pi Q
  simp_rw [hfac]
  have hl : (fun p : PoissonRectangleSample X => ∏ j,z j^F p j) = poissonTapeProduct f := by
    funext p
    exact (poissonTapeProduct_partition U z p).symm
  rw [hl,poisson_marked_product_law r ν f hfm hf0 hf1]
  have hid : iIndepFun (fun i (p : I→PoissonRectangleSample X) => poissonTapeProduct (g i) (p i))
      (Measure.pi Q) := iIndepFun_pi (fun i => (poissonTapeProduct_measurable _ (hgm i)).aemeasurable)
  rw [hid.integral_fun_prod_eq_prod_integral
    (fun i => ((poissonTapeProduct_measurable _ (hgm i)).comp (measurable_pi_apply i)).aestronglyMeasurable)]
  have hI (i : I) : (∫ p : I→PoissonRectangleSample X, poissonTapeProduct (g i) (p i) ∂Measure.pi Q) =
      Real.exp ((a i:ℝ)*((∫ x,g i x ∂μ i)-1)) := by
    let ev (p : I→PoissonRectangleSample X) := p i
    have mp : MeasurePreserving ev (Measure.pi Q) (Q i) := measurePreserving_eval Q i
    have E : (∫ p : I→PoissonRectangleSample X, poissonTapeProduct (g i) (p i) ∂Measure.pi Q) =
        ∫ p,poissonTapeProduct (g i) p ∂Q i := by
      rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (poissonTapeProduct_measurable _ (hgm i)).aestronglyMeasurable]
    rw [E]
    exact poisson_marked_product_law _ _ _ (hgm i) (hg0 i) (hg1 i)
  simp_rw [hI,← Real.exp_sum]
  congr 1
  exact he z

theorem poisson_superpose_pushed_window_counts {X I : Type*} [MeasurableSpace X] [Fintype I]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (a : I → ℝ≥0) (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (W : I→Set X) (hW : ∀ i,MeasurableSet (W i))
    (f : I→X→X) (hf : ∀ i,Measurable (f i))
    (hIntensity : (r:ℝ≥0∞) • ν =
      ∑ i, (a i:ℝ≥0∞) • ((μ i).restrict (W i)).map (f i))
    (d : ℕ) (U : Fin d→Set X) (hU : ∀ j,MeasurableSet (U j)) :
    (poissonRectangleLaw r ν).map (fun p j => poissonTapeCount (U j) p) =
      (Measure.pi (fun i => poissonRectangleLaw (a i) (μ i))).map
        (fun p j => ∑ i,poissonTapeCount ((W i) ∩ (f i ⁻¹' U j)) (p i)) := by
  let V (i : I) (j : Fin d) := W i ∩ (f i ⁻¹' U j)
  have hV (i j) : MeasurableSet (V i j) := (hW i).inter ((hf i) (hU j))
  apply poisson_superpose_count_marginal r ν a μ d U hU V hV
  intro z
  let q (x : X) := (∏ j : Fin d, if x∈U j then z j else 1)-1
  let g (i : I) (x : X) := (∏ j : Fin d, @ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1)-1
  let B := (∏ j : Fin d, max 1 |z j|)+1
  have qMeas : Measurable q := (Finset.measurable_prod _ fun j _ =>
    measurable_const.piecewise (hU j) measurable_const).sub measurable_const
  have qBound (x : X) : ‖q x‖ ≤ B := by
    unfold q B
    apply (norm_sub_le _ _).trans
    rw [norm_one,Real.norm_eq_abs,Finset.abs_prod]
    apply add_le_add_right
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
      split; exact le_max_right _ _; simpa using (le_max_left (1:ℝ) |z j|))
  have qInt (σ : Measure X) [IsFiniteMeasure σ] : Integrable q σ :=
    Integrable.of_bound qMeas.aestronglyMeasurable B (ae_of_all _ qBound)
  have gInt (i : I) : Integrable (g i) (μ i) := by
    have hE : g i = (W i).indicator (q ∘ f i) := by
      funext x
      by_cases hx : x∈W i
      · simp [V,g,q,hx,Function.comp_def]
      · simp [V,g,hx,Set.indicator_of_notMem hx]
    rw [hE]
    exact (Integrable.of_bound ((qMeas.comp (hf i)).aestronglyMeasurable) B
      (ae_of_all _ fun x => qBound (f i x))).indicator (hW i)
  have hL : ((∫ x,∏ j,if x∈U j then z j else 1 ∂ν)-1) = ∫ x,q x ∂ν := by
    have E (x : X) : (∏ j,if x∈U j then z j else 1) = q x + 1 := by simp [q]
    simp_rw [E]
    rw [integral_add (qInt ν) (integrable_const 1)]
    simp
  have hR (i : I) : ((∫ x,∏ j,@ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1 ∂μ i)-1) = ∫ x,g i x ∂μ i := by
    have E (x : X) : (∏ j,@ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1) = g i x + 1 := by simp [g]
    simp_rw [E]
    rw [integral_add (gInt i) (integrable_const 1)]
    simp
  change (r:ℝ) * ((∫ x, ∏ j, if x∈U j then z j else 1 ∂ν)-1) =
    ∑ i, (a i:ℝ) * ((∫ x, ∏ j, @ite ℝ (x∈V i j) (Classical.propDecidable (x∈V i j)) (z j) 1 ∂μ i)-1)
  rw [hL]
  simp_rw [hR]
  have hEq (i : I) : (∫ x,q x ∂((μ i).restrict (W i)).map (f i)) =
      ∫ x,g i x ∂μ i := by
    rw [integral_map (hf i).aemeasurable qMeas.aestronglyMeasurable, ← integral_indicator (hW i)]
    congr 1
    funext x
    by_cases hx : x∈W i
    · simp [V,g,q,hx]
    · simp [V,g,hx,Set.indicator_of_notMem hx]
  have hMapInt (i : I) : Integrable q ((↑(a i):ℝ≥0∞) • ((μ i).restrict (W i)).map (f i)) := by
    haveI : IsFiniteMeasure ((↑(a i):ℝ≥0∞) • ((μ i).restrict (W i)).map (f i)) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    exact qInt _
  have E := congrArg (fun σ : Measure X => ∫ x,q x ∂σ) hIntensity
  change (∫ x,q x ∂(r:ℝ≥0∞) • ν) =
    ∫ x,q x ∂(∑ i,(a i:ℝ≥0∞) • ((μ i).restrict (W i)).map (f i)) at E
  rw [integral_finset_sum_measure (fun i _ => hMapInt i),integral_smul_measure] at E
  simp_rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,hEq] at E
  exact E

#print axioms poisson_superpose_pushed_window_counts
#print axioms poisson_superpose_count_marginal
end AABFluid
