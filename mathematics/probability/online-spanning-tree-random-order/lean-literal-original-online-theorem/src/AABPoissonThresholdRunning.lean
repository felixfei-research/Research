import AABPoissonExpectedPrice
import AABActualThresholdUpper
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000
attribute [local irreducible] strictMarkedHistory actualPoissonVirtualReplay poissonPriceScore poissonThresholdPolicy
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem classIdealRate_running {K : ℕ} (z : State K) (c : Rates K) :
    (∑ j : ActiveType K,classIdealRate z j*(c j)^2/2) = running z c := by
  rw [running_eq_activeTypes]

theorem poissonThreshold_cost_flux_ideal_error {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (θ : ActiveType K→ℝ→ℝ) {M t : ℝ} (h0 : ∀ j,0≤θ j t) (h1 : ∀ j,θ j t≤M)
    (P : Finset (CheapPhysicalOffer n)) :
    |poissonPhysicalPriceFlux K M t (poissonThresholdPolicy θ) P -
      running (virtualState (actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P) K) (fun j => θ j t)| ≤
      (Fintype.card (ActiveType K):ℝ)*(((K:ℝ)+1/2)/(n:ℝ)*(M^2/2)) := by
  have hM : 0≤M := (h0 (Sum.inr ⟨0,by omega⟩)).trans (h1 _)
  rw [poissonThreshold_cost_flux_exact hn hK θ h0 h1 P,← classIdealRate_running,← Finset.sum_sub_distrib]
  let b := actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P
  let f (j : ActiveType K) := (poissonClassRate b j - classIdealRate (virtualState b K) j) * ((θ j t)^2/2)
  have he (j : ActiveType K) : poissonClassRate b j*(θ j t)^2/2 -
      classIdealRate (virtualState b K) j*(θ j t)^2/2 = f j := by unfold f; ring
  change |∑ j : ActiveType K, (poissonClassRate b j*(θ j t)^2/2 -
    classIdealRate (virtualState b K) j*(θ j t)^2/2)| ≤ _
  simp_rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (j : ActiveType K) : |f j| ≤ ((K:ℝ)+1/2)/(n:ℝ)*(M^2/2) := by
    unfold f
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(θ j t)^2/2)]
    exact mul_le_mul (poissonClassRate_error hn b j) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (h0 j) (h1 j) 2) (by norm_num)) (by positivity) (by positivity)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => H j))

theorem poissonPhysicalPriceFlux_time_measurable {n k : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (M : ℝ) (x : Fin k→CheapPhysicalOffer n) :
    Measurable (fun t => poissonPhysicalPriceFlux K M t A (strictMarkedHistory Prod.fst x t)) := by
  unfold poissonPhysicalPriceFlux
  apply Finset.measurable_sum
  intro e _
  have he : Measurable (fun q : ℝ×ℝ => ((q.1,e,q.2),x)) :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const
  have H : Measurable (fun q : ℝ×ℝ =>
      poissonPriceScore K M A (q.1,e,q.2) (strictMarkedHistory Prod.fst x q.1)) := by
    simpa only [Function.comp_def] using (poissonPriceScore_tape_measurable (k:=k) K M A hA).comp he
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem poissonPhysicalPriceFlux_time_bound {n : ℕ} (hn : 0<n)
    (K : ℕ) (A : PoissonVirtualRule n) {M : ℝ} (hM : 0≤M)
    (P : Finset (CheapPhysicalOffer n)) (t : ℝ) :
    ‖poissonPhysicalPriceFlux K M t A P‖≤M^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq : 0≤M/(n:ℝ) := by positivity
  have H (e : CompleteEdge n) :
      ‖∫ w in Ioc 0 (M/n),poissonPriceScore K M A (t,e,w) P‖≤ (M/(n:ℝ))*(M/n) := by
    have H' : ∀ᵐ w ∂(volume.restrict (Ioc 0 (M/(n:ℝ)))),
        ‖poissonPriceScore K M A (t,e,w) P‖≤M/n := by
      apply ae_of_all
      intro w
      obtain ⟨h0,h1⟩ := poissonPriceScore_range K hM A (t,e,w) P
      simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1
    simpa [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hq] using norm_integral_le_of_norm_le_const H'
  unfold poissonPhysicalPriceFlux
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun e _ => H e)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (CompleteEdge n):ℝ)≤(n:ℝ)^2 := by exact_mod_cast completeEdge_card_le n
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

#print axioms poissonThreshold_cost_flux_ideal_error
#print axioms poissonPhysicalPriceFlux_time_measurable
end AABFluid
