import AABPoissonMultiPGFUnique
import Mathlib.Probability.ProbabilityMassFunction.Integrals
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000

theorem finite_measure_singletons_real_summable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (μ : Measure X) [IsFiniteMeasure μ] :
    Summable (fun x : X=>μ.real {x}) := by
  apply ENNReal.summable_toReal
  have hp : Pairwise (fun x y : X => Disjoint ({x}:Set X) {y}) := by
    intro x y hxy
    simpa using hxy
  rw [← MeasureTheory.measure_iUnion hp (fun _ => measurableSet_singleton _)]
  exact measure_ne_top _ _

theorem count_vector_measure_pgf_unique (d : ℕ) (μ ν : Measure (Fin d→ℕ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z : Fin d→ℝ, (∀ i,0<z i) → (∀ i,z i≤1) →
      (∫ x,∏ i,z i^x i ∂μ)=(∫ x,∏ i,z i^x i ∂ν)) : μ=ν := by
  let a (x : Fin d→ℕ) := μ.real {x}-ν.real {x}
  have hμ := finite_measure_singletons_real_summable μ
  have hν := finite_measure_singletons_real_summable ν
  have hn : Summable (fun x => ‖a x‖) := by
    apply (hμ.add hν).of_norm_bounded
    intro x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have H := norm_sub_le (μ.real {x}) (ν.real {x})
    simpa [a,Real.norm_of_nonneg (measureReal_nonneg : 0≤μ.real {x}),
      Real.norm_of_nonneg (measureReal_nonneg : 0≤ν.real {x})] using H
  have hz (z : Fin d→ℝ) (h0 : ∀ i,0<z i) (h1 : ∀ i,z i≤1) :
      (∑' x,a x*(∏ i,z i^x i))=0 := by
    let f (x : Fin d→ℕ) := ∏ i,z i^x i
    have hf : Measurable f := measurable_of_countable _
    have hB (x : Fin d→ℕ) : ‖f x‖≤1 := by
      have H := power_product_mem_unit z (fun i => (h0 i).le) h1 x
      simpa [f,Real.norm_of_nonneg H.1] using H.2
    have hi (m : Measure (Fin d→ℕ)) [IsProbabilityMeasure m] : Integrable f m :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hB)
    have hms (m : Measure (Fin d→ℕ)) [IsProbabilityMeasure m] :
        Summable (fun x => m.real {x}*f x) :=
      (finite_measure_singletons_real_summable m).of_norm_bounded (fun x => by
        rw [norm_mul,Real.norm_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_right measureReal_nonneg (hB x))
    have H := h z h0 h1
    change (∫ x,f x ∂μ)=(∫ x,f x ∂ν) at H
    rw [integral_countable' (hi μ),integral_countable' (hi ν)] at H
    simp only [smul_eq_mul] at H
    change (∑' x,(μ.real {x}-ν.real {x})*f x)=0
    simp_rw [sub_mul]
    rw [Summable.tsum_sub (hms μ) (hms ν),H,sub_self]
  apply ext_iff_measureReal_singleton.mpr
  exact fun x => sub_eq_zero.mp (multivariate_real_pgf_all_coefficients_zero d a hn hz x)

theorem poissonTapeCount_measurable {X : Type*} [MeasurableSpace X] (U : Set X)
    (hU : MeasurableSet U) : Measurable (poissonTapeCount U) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→X => poissonTapeCount U ⟨k,x⟩) ⁻¹' s)
  suffices H : Measurable (fun x : Fin k→X => poissonTapeCount U ⟨k,x⟩) from H hs
  unfold poissonTapeCount
  dsimp only
  simp_rw [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.piecewise (hU.preimage (measurable_pi_apply i)) measurable_const

theorem poisson_pmf_integral_pgf (r : ℝ≥0) {z : ℝ} (h0 : 0≤z) (h1 : z≤1) :
    (∫ k : ℕ,z^k ∂(poissonPMF r).toMeasure) = Real.exp ((r:ℝ)*(z-1)) := by
  have hi : Integrable (fun k : ℕ => z^k) (poissonPMF r).toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ (fun k => by rw [Real.norm_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 h1))
  rw [(poissonPMF r).integral_eq_tsum _ hi]
  change (∑' k,(poissonPMF r k).toReal*z^k) = _
  have hk (k : ℕ) : (poissonPMF r k).toReal = poissonPMFReal r k := by
    change (ENNReal.ofReal (poissonPMFReal r k)).toReal=_
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  simp_rw [hk]
  exact (poisson_pmf_pgf r z).tsum_eq

theorem poisson_disjoint_count_vector_independent {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ) (U : Fin d→Set X)
    (hU : ∀ j,MeasurableSet (U j)) (hd : Set.PairwiseDisjoint Set.univ U) :
    (poissonRectangleLaw r ν).map (fun p j => poissonTapeCount (U j) p) =
      Measure.pi (fun j : Fin d => (poissonPMF (r*(ν (U j)).toNNReal)).toMeasure) := by
  let m := poissonRectangleLaw r ν
  let C (p : PoissonRectangleSample X) (j : Fin d) := poissonTapeCount (U j) p
  let μ := m.map C
  let law (j : Fin d) := (poissonPMF (r*(ν (U j)).toNNReal)).toMeasure
  haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability r ν
  have hC : Measurable C := measurable_pi_lambda _ (fun j => poissonTapeCount_measurable _ (hU j))
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.map_apply hC MeasurableSet.univ,Set.preimage_univ,measure_univ]
  haveI (j : Fin d) : IsProbabilityMeasure (law j) := by unfold law; infer_instance
  change μ=Measure.pi law
  apply count_vector_measure_pgf_unique
  intro z h0 h1
  have hF : Measurable (fun x : Fin d→ℕ => ∏ j,z j^x j) := measurable_of_countable _
  unfold μ
  rw [integral_map hC.aemeasurable hF.aestronglyMeasurable]
  change (∫ p,∏ j,z j^poissonTapeCount (U j) p ∂m) = _
  rw [poisson_marked_disjoint_counts_pgf r ν U hU hd z (fun j => (h0 j).le) h1]
  have hM (j : Fin d) : Measurable (fun k : ℕ=>z j^k) := measurable_of_countable _
  have hInd : iIndepFun (fun j (x : Fin d→ℕ) => z j^x j) (Measure.pi law) :=
    iIndepFun_pi (fun j => (hM j).aemeasurable)
  have he (j : Fin d) : (∫ x : Fin d→ℕ,z j^x j ∂Measure.pi law) = ∫ k : ℕ,z j^k ∂law j := by
    let ev (x : Fin d→ℕ) := x j
    have hmp : MeasurePreserving ev (Measure.pi law) (law j) := measurePreserving_eval law j
    rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable (hM j).aestronglyMeasurable]
  rw [hInd.integral_fun_prod_eq_prod_integral (fun j => ((hM j).comp (measurable_pi_apply j)).aestronglyMeasurable)]
  simp_rw [he]
  apply Finset.prod_congr rfl
  intro j _
  unfold law
  rw [poisson_pmf_integral_pgf _ (h0 j).le (h1 j)]
  rfl

#print axioms poisson_disjoint_count_vector_independent
end AABFluid
