import AABPoissonAuxiliaryPathwise
import AABActualTerminalPenalty
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
attribute [local irreducible] actualPoissonVirtualReplay strictMarkedHistory poissonPriceScore virtualState
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def genuinePoissonAuxCost {n : ℕ} (K : ℕ) (h M A : ℝ) (D : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) : ℝ :=
  poissonPaid K M D s + A*((virtualComponentCount (actualPoissonVirtualReplay K D
    (strictMarkedHistory Prod.fst s.2 h)):ℝ)-1)/n

theorem poissonAuxFluxValue_measurable {n : ℕ} (K : ℕ) {h M A : ℝ} (hh : 0≤h)
    (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D) :
    Measurable (poissonAuxFluxValue K h M A D) := by
  intro w hw
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→CheapPhysicalOffer n => poissonAuxFluxValue K h M A D ⟨k,x⟩) ⁻¹' w)
  suffices H : Measurable (fun x : Fin k→CheapPhysicalOffer n => poissonAuxFluxValue K h M A D ⟨k,x⟩) from H hw
  let X := Fin k→CheapPhysicalOffer n
  have hT : Measurable (fun x : X => terminal A (poissonStatePath K D ⟨k,x⟩ h)) := by
    have hp : Measurable (fun x : X => (h,x)) := measurable_const.prodMk measurable_id
    have hs : Measurable (fun b : VirtualPartition n => terminal A (virtualState b K)) := measurable_of_finite _
    unfold poissonStatePath
    exact hs.comp ((actualPoissonVirtualReplay_measurable K D hD).comp hp)
  have hf : Measurable (fun p : X×ℝ =>
      poissonPhysicalPriceFlux K M p.2 D (strictMarkedHistory Prod.fst p.1 p.2)) := by
    unfold poissonPhysicalPriceFlux
    apply Finset.measurable_sum
    intro e _
    have hp : Measurable (fun p : (X×ℝ)×ℝ => ((p.1.2,e,p.2),p.1.1)) :=
      (((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)).prodMk
        (measurable_fst.comp measurable_fst))
    have hh := (poissonPriceScore_tape_measurable K M D hD).comp hp
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  unfold poissonAuxFluxValue
  dsimp only
  simp_rw [intervalIntegral.integral_of_le hh]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable.add hT

theorem poissonAuxFluxValue_bounds {n : ℕ} (K : ℕ) (hn : 0<n) {h M A : ℝ}
    (hh : 0≤h) (hM : 0≤M) (hA : 0≤A) (D : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) :
    poissonAuxFluxValue K h M A D s ∈ Icc 0 (h*M^2+A) := by
  let f t := poissonPhysicalPriceFlux K M t D (strictMarkedHistory Prod.fst s.2 t)
  let z := poissonStatePath K D s h
  have hf (t : ℝ) : 0≤f t := by
    unfold f poissonPhysicalPriceFlux
    apply Finset.sum_nonneg
    intro e _
    exact integral_nonneg (fun y => (poissonPriceScore_range K hM D (t,e,y) _).1)
  have hf' : ‖∫ t in 0..h,f t‖≤h*M^2 := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=0) (b:=h) (C:=M^2)
      (f:=f) (ae_of_all volume (fun t _ => poissonPhysicalPriceFlux_time_bound hn K D hM _ t))
    simpa [abs_of_nonneg hh,mul_comm] using H
  have hz : feasible z := virtualState_feasible K _ hn
  have hZ : terminal A z ∈ Icc 0 A := by
    unfold terminal
    constructor
    · exact mul_nonneg hA (Finset.sum_nonneg (fun i _ => hz.1 i))
    · have H : (∑ i,z i)≤smallMass K z := by
        unfold smallMass
        apply Finset.sum_le_sum
        intro i _
        apply le_mul_of_one_le_left (hz.1 i)
        rw [Nat.cast_add,Nat.cast_one]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hm := H.trans hz.2
      exact (mul_le_mul_of_nonneg_left hm hA).trans_eq (mul_one A)
  have hg : 0≤∫ t in 0..h,f t := intervalIntegral.integral_nonneg hh (fun t _ => hf t)
  change (∫ t in 0..h,f t)+terminal A z ∈ _
  exact ⟨add_nonneg hg hZ.1,add_le_add ((le_abs_self _).trans hf') hZ.2⟩

theorem genuinePoissonAuxPenalty_measurable {n : ℕ} (K : ℕ) (h A : ℝ)
    (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D) :
    Measurable (fun s : PoissonRectangleSample (CheapPhysicalOffer n) =>
      A*((virtualComponentCount (actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst s.2 h)):ℝ)-1)/n) := by
  intro w hw
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→CheapPhysicalOffer n => A*((virtualComponentCount
    (actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst x h)):ℝ)-1)/n) ⁻¹' w)
  have hf : Measurable (fun b : VirtualPartition n => A*((virtualComponentCount b:ℝ)-1)/n) := measurable_of_finite _
  have he : Measurable (fun x : Fin k→CheapPhysicalOffer n => (h,x)) := measurable_const.prodMk measurable_id
  exact (hf.comp ((actualPoissonVirtualReplay_measurable K D hD).comp he)) hw

theorem poissonAuxFluxValue_expectation_error {n : ℕ} (hn : 2≤n) (K : ℕ) (hK : 1≤K)
    {h M A : ℝ} (hh : 0<h) (hM : 0<M) (hA : 0≤A) (D : PoissonVirtualRule n)
    (hD : TapeMeasurablePoissonRule D) :
    |(∫ s,genuinePoissonAuxCost K h M A D s
        ∂poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)) -
      (∫ s,poissonAuxFluxValue K h M A D s
        ∂poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M))| ≤ A/n := by
  let m := poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
  let T (s : PoissonRectangleSample (CheapPhysicalOffer n)) := terminal A (poissonStatePath K D s h)
  let U (s : PoissonRectangleSample (CheapPhysicalOffer n)) :=
    A*((virtualComponentCount (actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst s.2 h)):ℝ)-1)/n
  let F (s : PoissonRectangleSample (CheapPhysicalOffer n)) := ∫ t in 0..h,
    poissonPhysicalPriceFlux K M t D (strictMarkedHistory Prod.fst s.2 t)
  let P := poissonPaid K M D
  have hBound (s) : ‖U s-T s‖≤A/n := by
    rw [norm_sub_rev,Real.norm_eq_abs]
    exact terminal_gap_at_most_one K (actualPoissonVirtualReplay_valid K hK D _) hA (by omega)
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability _ _
  have hmT : Measurable T := by
    intro w hw
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun x : Fin k→CheapPhysicalOffer n => T ⟨k,x⟩) ⁻¹' w)
    have hf : Measurable (fun b : VirtualPartition n => terminal A (virtualState b K)) := measurable_of_finite _
    have he : Measurable (fun x : Fin k→CheapPhysicalOffer n => (h,x)) := measurable_const.prodMk measurable_id
    exact (hf.comp ((actualPoissonVirtualReplay_measurable K D hD).comp he)) hw
  have hU := genuinePoissonAuxPenalty_measurable K h A D hD
  have hiT : Integrable T m := by
    refine Integrable.of_bound hmT.aestronglyMeasurable A (ae_of_all _ (fun s => ?_))
    have hZ : feasible (poissonStatePath K D s h) := virtualState_feasible K _ (by omega)
    have hl : 0≤T s := mul_nonneg hA (Finset.sum_nonneg (fun i _ => hZ.1 i))
    rw [Real.norm_eq_abs,abs_of_nonneg hl]
    have H : (∑ i,poissonStatePath K D s h i)≤smallMass K (poissonStatePath K D s h) := by
      unfold smallMass
      apply Finset.sum_le_sum
      intro i _
      apply le_mul_of_one_le_left (hZ.1 i)
      rw [Nat.cast_add,Nat.cast_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hm := H.trans hZ.2
    exact (mul_le_mul_of_nonneg_left hm hA).trans_eq (mul_one A)
  have hiUdiff : Integrable (fun s => U s-T s) m := Integrable.of_bound
    (hU.sub hmT).aestronglyMeasurable _ (ae_of_all _ hBound)
  have hiU : Integrable U m := by
    have H := hiUdiff.add hiT
    change Integrable (fun s => U s-T s+T s) m at H
    simpa only [sub_add_cancel] using H
  have hiP : Integrable P m := poissonRectangleLaw_integrable_of_quadratic _ _ _
    (poissonPaid_measurable K M D hD) (by positivity) (poissonPaid_norm_bound K hM.le D)
  have hiFlux : Integrable (poissonAuxFluxValue K h M A D) m := by
    apply Integrable.of_bound (poissonAuxFluxValue_measurable K hh.le D hD).aestronglyMeasurable _
    apply ae_of_all
    intro s
    obtain ⟨h0,h1⟩ := poissonAuxFluxValue_bounds K (by omega : 0<n) hh.le hM.le hA D s
    simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hiF : Integrable F m := by
    have H (s) : poissonAuxFluxValue K h M A D s-T s=F s := by unfold poissonAuxFluxValue T F; ring
    have H' := hiFlux.sub hiT
    change Integrable (fun s => poissonAuxFluxValue K h M A D s-T s) m at H'
    simpa only [H] using H'
  change |(∫ s,P s + U s ∂m) - ∫ s,F s + T s ∂m|≤_
  rw [integral_add hiP hiU,integral_add hiF hiT,actualPoissonPaid_expected_flux hn K hh hM D hD]
  change |((∫ s,F s ∂m)+(∫ s,U s ∂m))-((∫ s,F s ∂m)+(∫ s,T s ∂m))|≤_
  rw [show ∀ a b c : ℝ, (a+b)-(a+c)=b-c by intros; ring,← integral_sub hiU hiT,← Real.norm_eq_abs]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all m hBound)

#print axioms poissonAuxFluxValue_expectation_error
end AABFluid
