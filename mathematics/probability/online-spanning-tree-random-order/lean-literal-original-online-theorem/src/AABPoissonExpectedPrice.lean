import AABPoissonPrice
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
attribute [local irreducible] poissonPriceScore strictMarkedHistory poissonPhysicalCoordinateFlux
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonPaid {n : ℕ} (K : ℕ) (M : ℝ) (A : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) : ℝ :=
  ∑ i : Fin s.1, poissonPriceScore K M A (s.2 i) (strictMarkedHistory Prod.fst s.2 (s.2 i).1)

theorem poissonPaid_measurable {n : ℕ} (K : ℕ) (M : ℝ)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) :
    Measurable (poissonPaid K M A) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→CheapPhysicalOffer n => poissonPaid K M A ⟨k,x⟩) ⁻¹' s)
  suffices hf : Measurable (fun x : Fin k→CheapPhysicalOffer n => poissonPaid K M A ⟨k,x⟩) from hf hs
  unfold poissonPaid
  dsimp only
  apply Finset.measurable_sum
  intro i _
  have hp : Measurable (fun x : Fin k→CheapPhysicalOffer n => (x i,x)) :=
    (measurable_pi_apply i).prodMk measurable_id
  exact (poissonPriceScore_tape_measurable K M A hA).comp hp

theorem poissonPaid_norm_bound {n : ℕ} (K : ℕ) {M : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (k : ℕ) (x : Fin k→CheapPhysicalOffer n) :
    ‖poissonPaid K M A ⟨k,x⟩‖≤M/n*((k:ℝ)+1)^2 := by
  unfold poissonPaid
  dsimp only
  have hf (i : Fin k) :
      ‖poissonPriceScore K M A (x i) (strictMarkedHistory Prod.fst x ((x i).1))‖ ≤ M/n := by
    rcases poissonPriceScore_range K hM A (x i) (strictMarkedHistory Prod.fst x ((x i).1)) with ⟨h0,h1⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (f:=fun i : Fin k =>
    ‖poissonPriceScore K M A (x i) (strictMarkedHistory Prod.fst x ((x i).1))‖)
    (g:=fun _ => M/n) (fun i _ => hf i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : 0≤(M/n)*(k:ℝ)*(k:ℝ) := by positivity
  have h' : 0≤(M/n)*(k:ℝ) := by positivity
  nlinarith only [h,h',show (0:ℝ)≤M/n by positivity]

theorem actualPoissonPaid_expected_flux {n : ℕ} (hn : 2≤n) (K : ℕ)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) :
    (∫ s,poissonPaid K M A s ∂poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)) =
      ∫ s, (∫ t in 0..h,poissonPhysicalPriceFlux K M t A (strictMarkedHistory Prod.fst s.2 t))
        ∂poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M) := by
  let ξ := cheapPhysicalClockFirstLaw n h M
  let r := cheapPoissonRate n h M
  let m := poissonRectangleLaw r ξ
  let G (k : ℕ) (q : CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n)) :=
    poissonPriceScore K M A q.1 (strictMarkedHistory Prod.fst q.2 q.1.1)
  let C (s : PoissonRectangleSample (CheapPhysicalOffer n)) := (r:ℝ)*∫ y,G s.1 (y,s.2) ∂ξ
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  have hG (k : ℕ) : Measurable (G k) := poissonPriceScore_tape_measurable K M A hA
  have hB (k : ℕ) (p : CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n)) : ‖G k p‖≤M/n := by
    rcases poissonPriceScore_range K hM.le A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) with ⟨h0,h1⟩
    simpa [G,Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hC : Measurable C := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun x : Fin k→CheapPhysicalOffer n => C ⟨k,x⟩) ⁻¹' s)
    suffices hc : Measurable (fun x : Fin k→CheapPhysicalOffer n => C ⟨k,x⟩) from hc hs
    exact measurable_const.mul (hG k).stronglyMeasurable.integral_prod_left.measurable
  have hCb (s : PoissonRectangleSample (CheapPhysicalOffer n)) : ‖C s‖≤(r:ℝ)*(M/n) := by
    unfold C
    rw [norm_mul,Real.norm_of_nonneg r.coe_nonneg]
    apply mul_le_mul_of_nonneg_left _ r.coe_nonneg
    simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all ξ (fun y => hB s.1 (y,s.2)))
  have hiC : Integrable C m := by
    haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability r ξ
    exact Integrable.of_bound hC.aestronglyMeasurable _ (ae_of_all _ hCb)
  have hiP : Integrable (poissonPaid K M A) m :=
    poissonRectangleLaw_integrable_of_quadratic r ξ _ (poissonPaid_measurable K M A hA)
      (by positivity) (poissonPaid_norm_bound K hM.le A)
  have hEq (s : PoissonRectangleSample (CheapPhysicalOffer n)) :
      C s = ∫ t in 0..h,poissonPhysicalPriceFlux K M t A (strictMarkedHistory Prod.fst s.2 t) := by
    let f (y : CheapPhysicalOffer n) := G s.1 (y,s.2)
    have hm : Measurable f := (hG s.1).comp (measurable_id.prodMk measurable_const)
    let b := poissonRawTime h
    let c := poissonRawLabelPrice n M
    haveI : IsFiniteMeasure b := by dsimp [b,poissonRawTime]; infer_instance
    haveI : IsFiniteMeasure c := by dsimp [c,poissonRawLabelPrice]; infer_instance
    have hi : Integrable f (b.prod c) := Integrable.of_bound hm.aestronglyMeasurable _
      (ae_of_all _ (fun y => hB s.1 (y,s.2)))
    change (r:ℝ)*(∫ y,f y ∂ξ) = _
    rw [cheapPhysicalClockFirst_integral_raw hn hh hM f hm,integral_prod _ hi,
      intervalIntegral.integral_of_le hh.le]
    change (∫ t,∫ y,f (t,y) ∂c ∂b) = ∫ t,poissonPhysicalPriceFlux K M t A
        (strictMarkedHistory Prod.fst s.2 t) ∂b
    apply integral_congr_ae
    apply ae_of_all
    intro t
    have hf : Integrable (fun y : CompleteEdge n×ℝ => f (t,y)) c :=
      Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
        (ae_of_all _ (fun y => hB s.1 ((t,y),s.2)))
    unfold c poissonRawLabelPrice at hf ⊢
    dsimp only
    rw [integral_prod _ hf,integral_count]
    rfl
  have hMecke := poissonRectangle_predictable_compensator r ξ Prod.fst (poissonPriceScore K M A)
    (B:=M/n) (by positivity) (fun z P => by
      obtain ⟨h0,h1⟩ := poissonPriceScore_range K hM.le A z P
      simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1) hG
  have hCE : poissonRectangleExpected r ξ (fun k x => C ⟨k,x⟩) =
      (r:ℝ)*(∑' k,poissonPMFReal r k * ∫ p,G k p ∂ξ.prod (Measure.pi fun _ : Fin k => ξ)) := by
    unfold poissonRectangleExpected C
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hi : Integrable (G k) (ξ.prod (Measure.pi fun _ : Fin k => ξ)) :=
      Integrable.of_bound (hG k).aestronglyMeasurable _ (ae_of_all _ (hB k))
    rw [integral_const_mul,integral_prod_symm _ hi]
    ring
  change (∫ s,poissonPaid K M A s ∂m) = _
  simp_rw [← hEq]
  rw [poissonRectangleLaw_expectation r ξ _ (poissonPaid_measurable K M A hA) hiP,
    poissonRectangleLaw_expectation r ξ _ hC hiC,hCE]
  exact hMecke

#print axioms actualPoissonPaid_expected_flux
end AABFluid
