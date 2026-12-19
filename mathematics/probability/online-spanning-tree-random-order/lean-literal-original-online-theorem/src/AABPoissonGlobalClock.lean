import AABPoissonPhysicalRepairAgreement
import AABPoissonSortedMarks
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem physical_clockFirst_noAtoms {n : ℕ} {h M : ℝ} (hh : 0≤h) (hM : 0≤M) :
    NoAtoms ((cheapPhysicalClockFirstLaw n h M).map Prod.fst) := by
  unfold cheapPhysicalClockFirstLaw
  rw [← (cheapPoisson_clock_first_probability n hh hM).map_eq]
  change NoAtoms (((cheapPoissonPointLaw n h M).map (clockFirstEquiv n)).map Prod.fst)
  rw [Measure.map_map measurable_fst (clockFirstEquiv n).measurable]
  exact cheapPoisson_clock_noAtoms n h M

theorem unitStripe_clock_distinct {n : ℕ} (hn : 2≤n) :
    ∀ᵐ q ∂unitPricePoissonStrip n, Injective (Prod.fst ∘ q.2) := by
  let μ := cheapPhysicalClockFirstLaw n 1 n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  letI : IsProbabilityMeasure μ := cheapPhysicalClockFirstLaw_probability hn (by norm_num) hn'
  letI : NoAtoms (μ.map Prod.fst) := physical_clockFirst_noAtoms (by norm_num) hn'.le
  change ∀ᵐ q ∂poissonRectangleLaw (cheapPoissonRate n 1 n) μ, _
  rw [poissonRectangleLaw]
  refine (Measure.ae_sum_iff.mpr fun k => Measure.ae_smul_measure ?_ _)
  exact (ae_map_iff (poissonRectangleSigma_inclusion_measurable k).aemeasurable
    (by
      change MeasurableSet {q : PoissonRectangleSample (CheapPhysicalOffer n) | Injective (Prod.fst ∘ q.2)}
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro m
      change MeasurableSet {q : Fin m→CheapPhysicalOffer n | Injective (Prod.fst ∘ q)}
      simp only [Injective,Set.setOf_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases h : i=j
      · simp [h]
      · simp only [h,imp_false]
        exact (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
          (measurable_fst.comp (measurable_pi_apply j))).compl)).mpr
    (iid_clock_no_ties μ measurable_fst k)

theorem unitStripe_clock_avoids {n : ℕ} (hn : 2≤n) (t : ℝ) :
    ∀ᵐ q ∂unitPricePoissonStrip n, ∀ i : Fin q.1, (q.2 i).1 ≠ t := by
  let μ := cheapPhysicalClockFirstLaw n 1 n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  letI : IsProbabilityMeasure μ := cheapPhysicalClockFirstLaw_probability hn (by norm_num) hn'
  letI : NoAtoms (μ.map Prod.fst) := physical_clockFirst_noAtoms (by norm_num) hn'.le
  change ∀ᵐ q ∂poissonRectangleLaw (cheapPoissonRate n 1 n) μ, _
  rw [poissonRectangleLaw]
  refine (Measure.ae_sum_iff.mpr fun k => Measure.ae_smul_measure ?_ _)
  have hS : MeasurableSet {q : PoissonRectangleSample (CheapPhysicalOffer n) |
        ∀ i : Fin q.1, (q.2 i).1 ≠ t} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro m
    change MeasurableSet {q : Fin m→CheapPhysicalOffer n | ∀ i, (q i).1 ≠ t}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i =>
      ((measurableSet_singleton t).preimage (measurable_fst.comp (measurable_pi_apply i))).compl
  apply (ae_map_iff (poissonRectangleSigma_inclusion_measurable k).aemeasurable hS).mpr
  change ∀ᵐ q : Fin k→CheapPhysicalOffer n ∂Measure.pi (fun _ : Fin k => μ), ∀ i : Fin k,(q i).1≠t
  apply ae_all_iff.mpr
  intro i
  have hb : ∀ᵐ u ∂μ,u.1≠t := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton t).compl).mp
    exact ae_iff.mpr (by simpa using (measure_singleton (μ:=μ.map Prod.fst) t))
  have H := measurePreserving_eval (fun _ : Fin k => μ) i
  apply (ae_map_iff H.measurable.aemeasurable
    ((measurableSet_singleton t).preimage measurable_fst).compl).mp
  rw [H.map_eq]
  exact hb

theorem unbounded_poisson_stripes_independent {n : ℕ} (hn : 2≤n) {i j : ℕ} (hij : i≠j) :
    IndepFun (fun p : UnboundedPoissonTape n => p i) (fun p => p j)
      (unboundedPoissonTapeLaw n hn) := by
  let μ := unitPricePoissonStrip n
  letI : IsProbabilityMeasure μ := unitPricePoissonStrip_probability hn
  let I : Finset ℕ := {i,j}
  let a : I := ⟨i,by simp [I]⟩
  let b : I := ⟨j,by simp [I]⟩
  have hne : a≠b := fun h => hij (congrArg Subtype.val h)
  have hP : (unboundedPoissonTapeLaw n hn).map I.restrict = Measure.pi (fun _ : I => μ) :=
    Measure.infinitePi_map_restrict _
  have hxy : IndepFun (fun p : I→PoissonRectangleSample (CheapPhysicalOffer n) => p a)
      (fun p => p b) (Measure.pi (fun _ : I => μ)) :=
    (iIndepFun_pi (μ:=fun _ : I => μ)
      (X:=fun _ (p : PoissonRectangleSample (CheapPhysicalOffer n)) => p)
      (fun _ => measurable_id.aemeasurable)).indepFun hne
  let u : (I→PoissonRectangleSample (CheapPhysicalOffer n)) → _ := fun p => p a
  let v : (I→PoissonRectangleSample (CheapPhysicalOffer n)) → _ := fun p => p b
  have hu : Measurable u := measurable_pi_apply a
  have hv : Measurable v := measurable_pi_apply b
  let P := unboundedPoissonTapeLaw n hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have hm  := Finset.measurable_restrict (X:=fun _ : ℕ => PoissonRectangleSample (CheapPhysicalOffer n)) I
  have H := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp hxy
  rw [← hP,Measure.map_map (hu.prodMk hv) hm,Measure.map_map hu hm,Measure.map_map hv hm] at H
  exact (indepFun_iff_map_prod_eq_prod_map_map (μ:=P) (hu.comp hm).aemeasurable
    (hv.comp hm).aemeasurable).mpr H

def stripeClockAt {n : ℕ} (i : ℕ) (p : PoissonRectangleSample (CheapPhysicalOffer n)) : ℝ :=
  if h : i<p.1 then (p.2 ⟨i,h⟩).1 else 0

theorem stripeClockAt_measurable {n : ℕ} (i : ℕ) : Measurable (stripeClockAt (n:=n) i) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  change MeasurableSet ((fun u : Fin m→CheapPhysicalOffer n => stripeClockAt i ⟨m,u⟩) ⁻¹' S)
  by_cases h : i<m
  · simpa [stripeClockAt,h] using (measurable_fst.comp (measurable_pi_apply (⟨i,h⟩ : Fin m))) hS
  · simpa [stripeClockAt,h] using (measurable_const (a:=(0:ℝ)) hS :
      MeasurableSet ((fun _ : Fin m→CheapPhysicalOffer n => (0:ℝ)) ⁻¹' S))

theorem stripeIndexValid_measurable {n : ℕ} (i : ℕ) :
    MeasurableSet {p : PoissonRectangleSample (CheapPhysicalOffer n) | i<p.1} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  change MeasurableSet {u : Fin m→CheapPhysicalOffer n | i<m}
  by_cases h : i<m <;> simp [h]

theorem stripePair_clock_distinct {n : ℕ} (hn : 2≤n) :
    ∀ᵐ p ∂(unitPricePoissonStrip n).prod (unitPricePoissonStrip n),
      ∀ i : Fin p.1.1, ∀ j : Fin p.2.1, (p.1.2 i).1≠(p.2.2 j).1 := by
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  have hm : MeasurableSet {p : X×X |
      ∀ i : Fin p.1.1, ∀ j : Fin p.2.1, (p.1.2 i).1≠(p.2.2 j).1} := by
    have E : {p : X×X | ∀ i : Fin p.1.1, ∀ j : Fin p.2.1, (p.1.2 i).1≠(p.2.2 j).1} =
        ⋂ i : ℕ, ⋂ j : ℕ, {p : X×X | i<p.1.1 ∧ j<p.2.1 →
          stripeClockAt i p.1 ≠ stripeClockAt j p.2} := by
      ext p
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro H i j h
        simpa [stripeClockAt,h.1,h.2] using H ⟨i,h.1⟩ ⟨j,h.2⟩
      · intro H i j
        simpa [stripeClockAt,i.isLt,j.isLt] using H i.val j.val ⟨i.isLt,j.isLt⟩
    rw [E]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (((stripeIndexValid_measurable i).preimage measurable_fst).inter
        ((stripeIndexValid_measurable j).preimage measurable_snd)).himp
        ((measurableSet_eq_fun ((stripeClockAt_measurable i).comp measurable_fst)
          ((stripeClockAt_measurable j).comp measurable_snd)).compl)
  letI := unitPricePoissonStrip_probability hn
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine ae_of_all _ fun x => ?_
  change ∀ᵐ y : X ∂unitPricePoissonStrip n, ∀ i : Fin x.1, ∀ j : Fin y.1, (x.2 i).1 ≠ (y.2 j).1
  apply ae_all_iff.mpr
  intro i
  exact (unitStripe_clock_avoids hn (x.2 i).1).mono fun _ H j => (H j).symm

theorem unbounded_poisson_global_clock_distinct {n : ℕ} (hn : 2≤n) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,
      Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1) := by
  let μ := unitPricePoissonStrip n
  letI : IsProbabilityMeasure μ := unitPricePoissonStrip_probability hn
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  let P := unboundedPoissonTapeLaw n hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have hIn : ∀ᵐ p ∂P, ∀ j,Injective (Prod.fst ∘ (p j).2) := by
    apply ae_all_iff.mpr
    intro j
    have H := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j
    exact H.quasiMeasurePreserving.ae (unitStripe_clock_distinct hn)
  have hOut : ∀ᵐ p ∂P, ∀ i j : ℕ, i≠j →
      ∀ u : Fin (p i).1, ∀ v : Fin (p j).1, ((p i).2 u).1≠((p j).2 v).1 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact ae_of_all _ fun _ H => (H hij).elim
    have hm (k : ℕ) : Measurable (fun p : UnboundedPoissonTape n => p k) := measurable_pi_apply k
    have H := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable).mp
      (unbounded_poisson_stripes_independent hn hij)
    change P.map (fun p => (p i,p j)) = _ at H
    have Hmap (k : ℕ) : P.map (fun p => p k) = μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).map_eq
    change P.map (fun p => (p i,p j)) = (P.map (fun p => p i)).prod (P.map (fun p => p j)) at H
    rw [Hmap,Hmap] at H
    have M : Measure.QuasiMeasurePreserving (fun p : UnboundedPoissonTape n => (p i,p j)) P (μ.prod μ) :=
      (MeasurePreserving.mk ((hm i).prodMk (hm j)) H).quasiMeasurePreserving
    exact (M.ae (stripePair_clock_distinct hn)).mono fun p hp _ => hp
  filter_upwards [hIn,hOut] with p hi ho
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  by_cases q : i=j
  · subst j
    have e := hi i h
    cases e
    rfl
  · exact (ho i j q u v h).elim

#print axioms unbounded_poisson_global_clock_distinct
#print axioms unitStripe_clock_distinct
#print axioms unitStripe_clock_avoids
#print axioms unbounded_poisson_stripes_independent
end AABFluid
