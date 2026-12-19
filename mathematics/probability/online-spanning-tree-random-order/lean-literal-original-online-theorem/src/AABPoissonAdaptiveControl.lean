import AABPoissonCheapestMark
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000
attribute [local irreducible] actualPoissonVirtualReplay strictMarkedHistory classEdges
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem poissonAcceptedMark_tape_measurable {n K k : ℕ} (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) :
    Measurable (fun p : CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n) =>
      poissonAcceptedMark (K:=K) A (strictMarkedHistory Prod.fst p.2 p.1.1) p.1.1 p.1.2.1 p.1.2.2) := by
  let X := CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n)
  let I (p : X) := markedFirstIndices Prod.fst p.2 p.1.1
  let b (p : X) := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst p.2 p.1.1)
  have hb : Measurable b := (actualPoissonVirtualReplay_measurable K A hA).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hI (L : Finset (Fin k)) : MeasurableSet {p : X | I p=L} :=
    (poisson_first_indices_fibers_measurable L).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hp (L : Finset (Fin k)) : Measurable (fun p : X => A p.1 (L.image p.2) (b p)) :=
    (hA k L).comp (measurable_fst.prodMk (measurable_snd.prodMk hb))
  have hd := poisson_measurable_finite_choice I hI (fun L p => A p.1 (L.image p.2) (b p)) hp
  have hh : Measurable (fun p : X => A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) (b p)) := by
    simpa only [I,markedFirstIndices_image] using hd
  have hh' : MeasurableSet {p : X | A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) (b p)=true} :=
    (measurableSet_singleton true).preimage hh
  exact measurable_const.piecewise hh' measurable_const

def poissonAdaptiveControl {n K : ℕ} (M : ℝ) (A : PoissonVirtualRule n)
    (P : Finset (CheapPhysicalOffer n)) (t : ℝ) (j : ActiveType K) : ℝ :=
  let C := classEdges (actualPoissonVirtualReplay K A P) K j
  (n:ℝ)*(∑ e ∈ C, ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w) / C.card

theorem poissonAcceptedMark_integral_bounds {n K : ℕ} {M t : ℝ} (hM : 0≤M) (A : PoissonVirtualRule n)
    (P : Finset (CheapPhysicalOffer n)) (e : CompleteEdge n)
    (hm : Measurable (fun w => poissonAcceptedMark (K:=K) A P t e w)) :
    (∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w)∈Icc 0 (M/n) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (M/(n:ℝ)))
  let f w := poissonAcceptedMark (K:=K) A P t e w
  have h0 (w) : 0≤f w := by unfold f poissonAcceptedMark; split <;> norm_num
  have h1 (w) : f w≤1 := by unfold f poissonAcceptedMark; split <;> norm_num
  have hi : Integrable f ν := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ (fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (h0 w)] using h1 w))
  refine ⟨integral_nonneg h0,(integral_mono hi (integrable_const 1) h1).trans_eq ?_⟩
  simp [ν,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (show 0≤M/(n:ℝ) by positivity)]

theorem poissonAdaptiveControl_bounds {n K : ℕ} (hn : 0<n) {M t : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (P : Finset (CheapPhysicalOffer n)) (j : ActiveType K)
    (hm : ∀ e, Measurable (fun w => poissonAcceptedMark (K:=K) A P t e w)) :
    poissonAdaptiveControl M A P t j∈Icc 0 M := by
  let C := classEdges (actualPoissonVirtualReplay K A P) K j
  let q e := ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w
  have hq e := poissonAcceptedMark_integral_bounds (K:=K) hM A P e (hm e)
  change (n:ℝ)*(∑ e∈C,q e)/(C.card:ℝ) ∈ Icc 0 M
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ => (hq e).1))) (by positivity)
  · by_cases hz : C.card=0
    · simpa [hz] using hM
    · have hc : 0<(C.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ hc).mpr
      have hN : (0:ℝ)<n := by exact_mod_cast hn
      have H : (∑ e∈C,q e)≤(C.card:ℝ)*(M/n) := by
        simpa using (Finset.sum_le_sum (s:=C) (fun e _ => (hq e).2))
      exact (mul_le_mul_of_nonneg_left H hN.le).trans_eq (by field_simp)

theorem poissonAdaptiveClassControl_exact {n K : ℕ} (hn : 0<n) (M t : ℝ)
    (A : PoissonVirtualRule n) (P : Finset (CheapPhysicalOffer n)) (j : ActiveType K) (i : Fin K) :
    (classJump K j i/n)*(∑ e∈classEdges (actualPoissonVirtualReplay K A P) K j,
      ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w) =
      poissonClassRate (actualPoissonVirtualReplay K A P) j * poissonAdaptiveControl M A P t j * classJump K j i := by
  let C := classEdges (actualPoissonVirtualReplay K A P) K j
  let q e := ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w
  change (classJump K j i/n)*(∑ e∈C,q e) =
    (C.card:ℝ)/(n:ℝ)^2 * ((n:ℝ)*(∑ e∈C,q e)/(C.card:ℝ))*classJump K j i
  by_cases hz : C.card = 0
  · have hC := Finset.card_eq_zero.mp hz
    simp [hC]
  · have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hc : (C.card:ℝ)≠0 := by exact_mod_cast hz
    field_simp

theorem poissonAdaptive_flux_exact {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : PoissonVirtualRule n) (i : Fin K) (M t : ℝ) (P : Finset (CheapPhysicalOffer n))
    (hP : ∀ z∈P,z.1<t) :
    poissonPhysicalCoordinateFlux A i M t P =
      ∑ j : ActiveType K,poissonClassRate (actualPoissonVirtualReplay K A P) j *
        poissonAdaptiveControl M A P t j * classJump K j i := by
  rw [poissonPhysicalCoordinateFlux_exact hn hK A i M t P hP]
  exact Finset.sum_congr rfl (fun j _ => poissonAdaptiveClassControl_exact hn M t A P j i)

theorem poissonAdaptiveClass_price_lower {n K : ℕ} (hn : 0<n) {M t : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (P : Finset (CheapPhysicalOffer n)) (j : ActiveType K)
    (hm : ∀ e, Measurable (fun w => poissonAcceptedMark (K:=K) A P t e w)) :
    poissonClassRate (actualPoissonVirtualReplay K A P) j * (poissonAdaptiveControl M A P t j)^2/2 ≤
      ∑ e ∈ classEdges (actualPoissonVirtualReplay K A P) K j,
        ∫ w in Ioc 0 (M/n),w*poissonAcceptedMark (K:=K) A P t e w := by
  let C := classEdges (actualPoissonVirtualReplay K A P) K j
  let q e := ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w
  let u e := ∫ w in Ioc 0 (M/n),w*poissonAcceptedMark (K:=K) A P t e w
  have hJ (e : CompleteEdge n) : (q e)^2/2≤u e :=
    poisson_cheapest_adaptive_mark (by positivity) _ (hm e)
      (fun w => by unfold poissonAcceptedMark; split <;> norm_num)
      (fun w => by unfold poissonAcceptedMark; split <;> norm_num)
  change (C.card:ℝ)/(n:ℝ)^2 * ((n:ℝ)*(∑ e∈C,q e)/(C.card:ℝ))^2/2 ≤ ∑ e∈C,u e
  by_cases hz : C.card=0
  · have hC := Finset.card_eq_zero.mp hz
    simp [hC]
  · have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hc : 0<(C.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hr : (C.card:ℝ)/(n:ℝ)^2 * ((n:ℝ)*(∑ e∈C,q e)/(C.card:ℝ))^2/2 =
        (∑ e∈C,q e)^2/(C.card:ℝ)/2 := by field_simp
    rw [hr]
    have HS : (∑ e∈C,q e)^2/(C.card:ℝ) ≤ ∑ e∈C,(q e)^2 :=
      (div_le_iff₀ hc).mpr (by simpa [mul_comm] using (sq_sum_le_card_mul_sum_sq (s:=C) (f:=q)))
    refine (div_le_div_of_nonneg_right HS (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun e _ => hJ e)

theorem poissonAdaptive_price_ge_running {n K : ℕ} (hn : 0<n) (hK : 1≤K) {M t : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (P : Finset (CheapPhysicalOffer n))
    (hm : ∀ e, Measurable (fun w => poissonAcceptedMark (K:=K) A P t e w)) :
    running (virtualState (actualPoissonVirtualReplay K A P) K) (poissonAdaptiveControl M A P t) ≤
      poissonPhysicalPriceFlux K M t A P + (Fintype.card (ActiveType K):ℝ)*(((K:ℝ)+1/2)/(n:ℝ)*(M^2/2)) := by
  let b := actualPoissonVirtualReplay K A P
  let u : Rates K := poissonAdaptiveControl M A P t
  let E := ((K:ℝ)+1/2)/(n:ℝ)
  have hE : 0≤E := by unfold E; positivity
  rw [← classIdealRate_running,poissonPhysicalPriceFlux_exact hK]
  calc
    _ ≤ ∑ j : ActiveType K,
        (poissonClassRate b j * (u j)^2/2 + E*(M^2/2)) := by
      apply Finset.sum_le_sum
      intro j _
      have hr : classIdealRate (virtualState b K) j-poissonClassRate b j ≤ E := by
        have H := (neg_le_abs (poissonClassRate b j-classIdealRate (virtualState b K) j)).trans
          (poissonClassRate_error hn b j)
        simpa only [neg_sub] using H
      have hu := poissonAdaptiveControl_bounds hn hM A P j hm
      have hsq : (u j)^2/2≤M^2/2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 _) (by norm_num)
      have H := mul_le_mul hr hsq (by positivity : 0≤(u j)^2/2) hE
      change classIdealRate (virtualState b K) j * (u j)^2/2 ≤ _
      linarith only [H]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact add_le_add_right (Finset.sum_le_sum (fun j _ => poissonAdaptiveClass_price_lower hn hM A P j hm)) _

theorem poissonAdaptive_path_isControl {n K : ℕ} (hn : 0<n) {M : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) :
    isControl M (fun t => poissonAdaptiveControl (K:=K) M A (strictMarkedHistory Prod.fst s.2 t) t) := by
  let b (t : ℝ) := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)
  have hp : Measurable (fun t : ℝ => (t,s.2)) := measurable_id.prodMk measurable_const
  have hb : Measurable b := (actualPoissonVirtualReplay_measurable K A hA).comp hp
  have he (e : CompleteEdge n) : Measurable (fun q : ℝ×ℝ =>
      poissonAcceptedMark (K:=K) A (strictMarkedHistory Prod.fst s.2 q.1) q.1 e q.2) := by
    have hf : Measurable (fun q : ℝ×ℝ => ((q.1,e,q.2),s.2)) :=
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const
    simpa only [Function.comp_def] using (poissonAcceptedMark_tape_measurable (K:=K) (k:=s.1) A hA).comp hf
  refine ⟨measurable_pi_lambda _ (fun j => ?_),fun t => ⟨fun j => ?_,fun j => ?_⟩⟩
  · let F (t : ℝ) (e : CompleteEdge n) := ∫ w in Ioc 0 (M/n),
      poissonAcceptedMark (K:=K) A (strictMarkedHistory Prod.fst s.2 t) t e w
    have hF (e : CompleteEdge n) : Measurable (fun t => F t e) :=
      (he e).stronglyMeasurable.integral_prod_right'.measurable
    have hm (e : CompleteEdge n) : MeasurableSet {t : ℝ | e∈classEdges (b t) K j} :=
      hb ((Set.to_countable {q : VirtualPartition n | e∈classEdges q K j}).measurableSet)
    have hs : Measurable (fun t => ∑ e∈classEdges (b t) K j,F t e) := by
      have hV (t : ℝ) : (∑ e∈classEdges (b t) K j,F t e) =
          ∑ e : CompleteEdge n, if e∈classEdges (b t) K j then F t e else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext e
        simp
      simp_rw [hV]
      exact Finset.measurable_sum _ (fun e _ => (hF e).piecewise (hm e) measurable_const)
    have hD : Measurable (fun t : ℝ => ((classEdges (b t) K j).card:ℝ)) :=
      (measurable_of_finite (fun q : VirtualPartition n => ((classEdges q K j).card:ℝ))).comp hb
    exact (measurable_const.mul hs).div hD
  · apply (poissonAdaptiveControl_bounds hn hM A _ j _).1
    intro e
    exact (he e).comp (measurable_const.prodMk measurable_id)
  · apply (poissonAdaptiveControl_bounds hn hM A _ j _).2
    intro e
    exact (he e).comp (measurable_const.prodMk measurable_id)

theorem poissonAdaptive_flux_ideal_error {n K : ℕ} (hn : 0<n) (hK : 1≤K) {M t : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (i : Fin K) (P : Finset (CheapPhysicalOffer n))
    (hP : ∀ z∈P,z.1<t)
    (hm : ∀ e, Measurable (fun w => poissonAcceptedMark (K:=K) A P t e w)) :
    |poissonPhysicalCoordinateFlux A i M t P -
      dynamics (virtualState (actualPoissonVirtualReplay K A P) K) (poissonAdaptiveControl M A P t) i|
      ≤ poissonRateRemainder n K M := by
  rw [poissonAdaptive_flux_exact hn hK A i M t P hP,← poissonIdealControlledFlux_eq_dynamics,
    poissonIdealControlledFlux,← Finset.sum_sub_distrib]
  let b := actualPoissonVirtualReplay K A P
  let u : Rates K := poissonAdaptiveControl M A P t
  let f (j : ActiveType K) := (poissonClassRate b j-classIdealRate (virtualState b K) j)*u j*classJump K j i
  have he (j : ActiveType K) : poissonClassRate b j*u j*classJump K j i -
      classIdealRate (virtualState b K) j*u j*classJump K j i = f j := by unfold f; ring
  change |∑ j : ActiveType K, (poissonClassRate b j*u j*classJump K j i -
    classIdealRate (virtualState b K) j*u j*classJump K j i)| ≤ _
  simp_rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (j : ActiveType K) : |f j|≤((K:ℝ)+1/2)/(n:ℝ)*M*2 := by
    have hu := poissonAdaptiveControl_bounds hn hM A P j hm
    unfold f
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1]
    exact mul_le_mul (mul_le_mul (poissonClassRate_error hn b j) hu.2 hu.1 (by positivity))
      (poissonClassJump_bound j i) (abs_nonneg _) (by positivity)
  simpa [poissonRateRemainder] using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => H j))

#print axioms poissonAdaptive_path_isControl
#print axioms poissonAdaptive_flux_ideal_error
#print axioms poissonAdaptive_price_ge_running
#print axioms poissonAcceptedMark_tape_measurable
#print axioms poissonAdaptiveControl_bounds
#print axioms poissonAdaptive_flux_exact
end AABFluid
