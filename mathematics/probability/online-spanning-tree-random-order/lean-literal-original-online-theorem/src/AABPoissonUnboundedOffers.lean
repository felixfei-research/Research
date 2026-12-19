import AABPoissonPhysicalBridge
import Mathlib.Probability.ProductMeasure
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def unitPricePoissonStrip (n : ℕ) : Measure (PoissonRectangleSample (CheapPhysicalOffer n)) :=
  poissonAuxLaw n 1 n

abbrev UnboundedPoissonTape (n : ℕ) := ℕ→PoissonRectangleSample (CheapPhysicalOffer n)

theorem unitPricePoissonStrip_probability {n : ℕ} (hn : 2≤n) :
    IsProbabilityMeasure (unitPricePoissonStrip n) :=
  poissonAuxLaw_probability hn (by norm_num) (by exact_mod_cast (show 0<n by omega))

def unboundedPoissonTapeLaw (n : ℕ) (hn : 2≤n) : Measure (UnboundedPoissonTape n) := by
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  exact Measure.infinitePi (fun _ : ℕ => unitPricePoissonStrip n)

theorem unboundedPoissonTapeLaw_probability {n : ℕ} (hn : 2≤n) :
    IsProbabilityMeasure (unboundedPoissonTapeLaw n hn) := by
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  unfold unboundedPoissonTapeLaw
  infer_instance

def shiftedPoissonOffer {n : ℕ} (j : ℕ) (z : CheapPhysicalOffer n) : CheapPhysicalOffer n :=
  (z.1,z.2.1,(j:ℝ)+z.2.2)

theorem unboundedPoissonTape_finite_cylinders {n : ℕ} (hn : 2≤n)
    (J : Finset ℕ) (S : ℕ→Set (PoissonRectangleSample (CheapPhysicalOffer n)))
    (hS : ∀ j∈J, MeasurableSet (S j)) :
    unboundedPoissonTapeLaw n hn ((J : Set ℕ).pi S) = ∏ j∈J,unitPricePoissonStrip n (S j) := by
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  exact Measure.infinitePi_pi (fun _ : ℕ => unitPricePoissonStrip n) hS

theorem physicalUnitStrip_support {n : ℕ} (hn : 2≤n) :
    ∀ᵐ z ∂cheapPhysicalClockFirstLaw n 1 n, z.1∈Set.Ioc (0:ℝ) 1 ∧ z.2.2∈Set.Ioc (0:ℝ) 1 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let S : Set (CheapPhysicalOffer n) := (Set.Ioc 0 1) ×ˢ (Set.univ ×ˢ (Set.Ioc 0 1))
  have hS : MeasurableSet S := measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)
  have H := cheapPoisson_clock_first_probability n (h:=1) (M:=n) (by norm_num) hn'.le
  have heS : ∀ z : CheapPhysicalOffer n, z∈S ↔ z.1∈Set.Ioc (0:ℝ) 1 ∧ z.2.2∈Set.Ioc (0:ℝ) 1 := by
    intro z; simp [S]
  simp_rw [← heS]
  change ∀ᵐ z ∂(normPoissonMeasure (poissonRawTime 1)).prod
    (normPoissonMeasure (poissonRawLabelPrice n n)),z∈S
  rw [← H.map_eq]
  apply (ae_map_iff H.measurable.aemeasurable hS).mpr
  have he (z : PoissonMarkedOffer n) : clockFirstEquiv n z ∈ S ↔
      z∈ (Set.univ ×ˢ (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1)) := by
    change (z.2.1,z.1,z.2.2)∈S ↔ _
    simp [S]
  change ∀ᵐ z ∂cheapPoissonPointLaw n 1 n,clockFirstEquiv n z∈S
  simp_rw [he]
  unfold cheapPoissonPointLaw
  refine Measure.ae_smul_measure ?_ _
  have hn0 : (n:ℝ)≠0 := hn'.ne'
  unfold cheapPoissonIntensity
  rw [div_self hn0]
  let b := ((volume : Measure ℝ).restrict (Set.Ioc 0 1)).prod
    ((volume : Measure ℝ).restrict (Set.Ioc 0 1))
  have hB : ∀ᵐ q ∂b, q∈Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1 := by
    let u := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
    change ∀ᵐ q ∂u.prod u,q∈Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
    have hm : MeasurableSet (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    apply (Measure.ae_prod_iff_ae_ae (μ:=u) (ν:=u) hm).mpr
    have hu : ∀ᵐ t ∂u,t∈Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hu] with t ht
    exact hu.mono (fun p hp => ⟨ht,hp⟩)
  next =>
    change ∀ᵐ q ∂(Measure.count : Measure (CompleteEdge n)).prod b,
      q∈ (Set.univ ×ˢ (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1))
    have hme : MeasurableSet ((Set.univ : Set (CompleteEdge n)) ×ˢ
        (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1)) :=
      MeasurableSet.univ.prod (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (Measure.ae_prod_iff_ae_ae hme).mpr (ae_of_all _ (fun e => hB.mono (fun z hz => ⟨Set.mem_univ e,hz⟩)))

theorem poissonRectangleLaw_marks_support {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (S : Set X)
    (hS : MeasurableSet S) (h : ∀ᵐ z ∂ν,z∈S) :
    ∀ᵐ s ∂poissonRectangleLaw r ν, ∀ j : Fin s.1,s.2 j∈S := by
  have hset : MeasurableSet {s : PoissonRectangleSample X | ∀ j : Fin s.1,s.2 j∈S} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet {x : Fin k→X | ∀ j : Fin k,x j∈S}
    rw [show {x : Fin k→X | ∀ j : Fin k,x j∈S} = ⋂ j : Fin k,{x : Fin k→X | x j∈S} by ext x; simp]
    exact MeasurableSet.iInter (fun j => hS.preimage (measurable_pi_apply j))
  unfold poissonRectangleLaw
  apply Measure.ae_sum_iff.mpr
  intro k
  refine Measure.ae_smul_measure ?_ _
  apply (ae_map_iff (poissonRectangleSigma_inclusion_measurable k).aemeasurable hset).mpr
  change ∀ᵐ x ∂Measure.pi (fun _ : Fin k => ν), ∀ j : Fin k,x j∈S
  apply Filter.eventually_all.mpr
  intro j
  exact (measurePreserving_eval (fun _ : Fin k => ν) j).quasiMeasurePreserving.ae h

theorem unboundedPoissonTape_shifted_support {n : ℕ} (hn : 2≤n) :
    ∀ᵐ s ∂unboundedPoissonTapeLaw n hn, ∀ j : ℕ, ∀ i : Fin (s j).1,
      (shiftedPoissonOffer j ((s j).2 i)).1∈Set.Ioc (0:ℝ) 1 ∧
      (shiftedPoissonOffer j ((s j).2 i)).2.2∈Set.Ioc (j:ℝ) (j+1) := by
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  haveI := cheapPhysicalClockFirstLaw_probability hn (h:=1) (M:=n) (by norm_num) hn'
  have hs := poissonRectangleLaw_marks_support (cheapPoissonRate n 1 n)
    (cheapPhysicalClockFirstLaw n 1 n)
    (Set.Ioc 0 1 ×ˢ (Set.univ ×ˢ Set.Ioc 0 1)) (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc))
    ((physicalUnitStrip_support hn).mono (fun z h => ⟨h.1,Set.mem_univ _,h.2⟩))
  apply ae_all_iff.mpr
  intro j
  have H : ∀ᵐ s ∂unitPricePoissonStrip n, ∀ i : Fin s.1,
      (shiftedPoissonOffer j (s.2 i)).1∈Set.Ioc (0:ℝ) 1 ∧
      (shiftedPoissonOffer j (s.2 i)).2.2∈Set.Ioc (j:ℝ) (j+1) := by
    filter_upwards [hs] with s hs
    intro i
    obtain ⟨ht,_,hp⟩ := hs i
    exact ⟨ht,by unfold shiftedPoissonOffer; constructor <;> linarith [hp.1,hp.2]⟩
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae H

theorem unboundedPoissonTape_finite_price_windows {n : ℕ} (hn : 2≤n) :
    ∀ᵐ s ∂unboundedPoissonTapeLaw n hn, ∀ B : ℝ, Set.Finite
      {p : Σ j : ℕ, Fin (s j).1 | (shiftedPoissonOffer p.1 ((s p.1).2 p.2)).2.2≤B} := by
  filter_upwards [unboundedPoissonTape_shifted_support hn] with s hs
  intro B
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have hfinite : ({p : Σ j : ℕ, Fin (s j).1 | p.1 < N} : Set _).Finite := by
    let f : (Σ j : Fin N, Fin (s j.val).1) → (Σ j : ℕ, Fin (s j).1) := fun p => ⟨p.1.val,p.2⟩
    have he : Set.range f = {p : Σ j : ℕ, Fin (s j).1 | p.1 < N} := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        exact q.1.isLt
      · intro h
        exact ⟨⟨⟨p.1,h⟩,p.2⟩,rfl⟩
    rw [← he]
    exact Set.finite_range _
  apply hfinite.subset
  intro p hp
  have H := (hs p.1 p.2).2.1
  exact_mod_cast (H.trans_le hp).trans hN

#print axioms unboundedPoissonTape_finite_cylinders
#print axioms unboundedPoissonTape_finite_price_windows
end AABFluid
