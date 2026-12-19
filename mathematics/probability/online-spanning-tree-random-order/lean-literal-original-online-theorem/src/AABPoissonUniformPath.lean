import AABPoissonThresholdDrift
import AABRightContinuity
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 650000
attribute [local irreducible] poissonCoordinateScore strictMarkedHistory
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem poisson_rawTime_cut_as_interval {h a : ℝ} (ha : a∈Icc 0 h) (f : ℝ→ℝ) :
    (∫ t in Iio a, f t ∂poissonRawTime h) = ∫ t in 0..a, f t := by
  rw [poissonRawTime,Measure.restrict_restrict measurableSet_Iio,intervalIntegral.integral_of_le ha.1]
  have he : Iio a ∩ Ioc 0 h=Ioo 0 a := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioc,Set.mem_Ioo]
    exact ⟨fun H => ⟨H.2.1,H.1⟩,fun H => ⟨H.2,H.1,H.2.le.trans ha.2⟩⟩
  rw [he,restrict_Ioo_eq_restrict_Ioc]

theorem poissonPhysicalFlux_time_measurable {n K : ℕ} (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (i : Fin K) (M : ℝ)
    {k : ℕ} (x : Fin k→CheapPhysicalOffer n) :
    Measurable (fun t => poissonPhysicalCoordinateFlux A i M t (strictMarkedHistory Prod.fst x t)) := by
  unfold poissonPhysicalCoordinateFlux
  apply Finset.measurable_sum
  intro e _
  have H : Measurable (fun q : ℝ×ℝ =>
      poissonCoordinateScore A i (q.1,e,q.2) (strictMarkedHistory Prod.fst x q.1)) := by
    have he : Measurable (fun q : ℝ×ℝ => ((q.1,e,q.2),x)) :=
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const
    simpa only [Function.comp_def] using (poissonCoordinateScore_tape_measurable (k:=k) A hA i).comp he
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem poissonPhysicalFlux_time_bound {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : PoissonVirtualRule n) (i : Fin K) {M : ℝ} (hM : 0≤M)
    (P : Finset (CheapPhysicalOffer n)) (t : ℝ) :
    ‖poissonPhysicalCoordinateFlux A i M t P‖ ≤ 2*M := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq : 0≤M/(n:ℝ) := by positivity
  have H (e : CompleteEdge n) :
      ‖∫ w in Ioc 0 (M/n),poissonCoordinateScore A i (t,e,w) P‖≤ (2/(n:ℝ))*(M/n) := by
    have H' := norm_integral_le_of_norm_le_const
      (ae_of_all (volume.restrict (Ioc 0 (M/(n:ℝ)))) (fun w =>
        poisson_coordinate_score_norm hn hK A i (t,e,w) P))
    simpa [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hq] using H'
  unfold poissonPhysicalCoordinateFlux
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun e _ => H e)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (CompleteEdge n):ℝ)≤(n:ℝ)^2 := by exact_mod_cast completeEdge_card_le n
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

theorem poissonHistory_left_eventually {X : Type*} [DecidableEq X] (clock : X→ℝ)
    {k : ℕ} (x : Fin k→X) (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, strictMarkedHistory clock x s = strictMarkedHistory clock x t := by
  have h (j : Fin k) : ∀ᶠ s in 𝓝[≤] t, (clock (x j)<s ↔ clock (x j)<t) := by
    by_cases hj : clock (x j)<t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hj)] with s hs
      exact iff_of_true hs hj
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_false (fun H => hj (H.trans_le hs)) hj
  filter_upwards [Filter.eventually_all.mpr h] with s hs
  unfold strictMarkedHistory
  congr 1
  ext j
  simp [hs j]

def poissonVirtualNoise {n K : ℕ} (h M : ℝ) (A : PoissonVirtualRule n) (i : Fin K)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) (a : ℝ) : ℝ :=
  virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 a)) K i -
    virtualState (initialPartition n) K i -
    strictScoreCompensator (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
      Prod.fst (poissonCoordinateScore A i) a (strictMarkedHistory Prod.fst s.2 a)

theorem poissonVirtualNoise_integral {n K : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) (i : Fin K)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) {t : ℝ} (ht : t∈Icc 0 h) :
    poissonVirtualNoise h M A i s t =
      virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) K i -
        virtualState (initialPartition n) K i - ∫ v in 0..t, poissonPhysicalCoordinateFlux A i M v (strictMarkedHistory Prod.fst s.2 v) := by
  unfold poissonVirtualNoise
  let S := Finset.univ.image s.2
  have hS (v : ℝ) : S.filter (fun w => w.1<v) = strictMarkedHistory Prod.fst s.2 v := by
    ext z
    rw [strictMarkedHistory]
    simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩; exact ⟨j,hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,rfl⟩,hj⟩
  have hf : Measurable (fun z : CheapPhysicalOffer n =>
      poissonCoordinateScore A i z (S.filter (fun w => w.1<z.1))) := by
    simp_rw [hS]
    have hp : Measurable (fun z : CheapPhysicalOffer n => (z,s.2)) := measurable_id.prodMk measurable_const
    simpa only [Function.comp_def] using (poissonCoordinateScore_tape_measurable (k:=s.1) A hA i).comp hp
  have H := actualPoissonCoordinate_compensator_is_flux hn hh hM A i S t hf
  simp_rw [hS] at H
  rw [H,poisson_rawTime_cut_as_interval ht]

theorem poissonVirtualNoise_left_continuous {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M : ℝ} (hh : 0<h) (hM : 0<M)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) (i : Fin K)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) {a : ℝ} (ha : a∈Icc 0 h) :
    ContinuousWithinAt (poissonVirtualNoise h M A i s) (Icc 0 a) a := by
  let b t := poissonPhysicalCoordinateFlux A i M t (strictMarkedHistory Prod.fst s.2 t)
  have hb : IntervalIntegrable b volume 0 h := bounded_interval_integrable_vector
    (poissonPhysicalFlux_time_measurable A hA i M s.2).stronglyMeasurable hh.le
    (fun t _ => poissonPhysicalFlux_time_bound (by omega) hK A i hM.le _ t)
  have hval (t : ℝ) (ht : t∈Icc 0 h) := poissonVirtualNoise_integral hn hh hM A hA i s ht
  have hhD : Icc 0 a ⊆ Icc 0 h := Icc_subset_Icc_right ha.2
  have hp := intervalIntegral.continuousOn_primitive_interval' (a:=0) hb left_mem_uIcc
  rw [uIcc_of_le hh.le] at hp
  have hp' := (hp a ha).mono hhD
  have hsub : Icc 0 a ⊆ Iic a := fun _ ht => ht.2
  have hF := (poissonHistory_left_eventually Prod.fst s.2 a).filter_mono (nhdsWithin_mono _ hsub)
  let c := virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 a)) K i -
    virtualState (initialPartition n) K i
  have he : poissonVirtualNoise h M A i s =ᶠ[𝓝[Icc 0 a] a] (fun t => c - ∫ v in 0..t,b v) := by
    filter_upwards [hF,self_mem_nhdsWithin] with t ht ht'
    rw [hval t (hhD ht'),ht]
  unfold ContinuousWithinAt at hp' ⊢
  rw [tendsto_congr' he,hval a ha]
  exact tendsto_const_nhds.sub hp'

theorem poissonVirtualNoise_left_rational {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (i : Fin K)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) {a ε : ℝ} (ha : a∈Icc 0 h) (ha0 : 0<a)
    (hε : ε<‖poissonVirtualNoise h M A i s a‖) :
    ∃ q : ℚ, 0<(q:ℝ) ∧ (q:ℝ)<a ∧ ε<‖poissonVirtualNoise h M A i s q‖ := by
  have hc := (poissonVirtualNoise_left_continuous hn hK hh hM A hA i s ha).norm
  have hev : {t | ε<‖poissonVirtualNoise h M A i s t‖} ∈ 𝓝[Icc 0 a] a :=
    hc (Ioi_mem_nhds hε)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn (max_lt (by linarith : a-d<a) ha0)
  have hq0 := (le_max_right (a-d) 0).trans_lt hq
  have hqd := (le_max_left (a-d) 0).trans_lt hq
  refine ⟨q,hq0,hqa,hD ⟨?_,hq0.le,hqa.le⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hqa)]
  linarith

theorem actualPoissonVirtual_measurable_rule_uniform_error {n K : ℕ} (hn : 2≤n)
    (hK : 1≤K) {h M : ℝ} (hh : 0<h) (hM : 0<M) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (i : Fin K) {ε : ℝ} (hε : 0<ε) :
    ENNReal.ofReal (ε^2) *
      poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
        {s | ∃ t∈Icc 0 h, ε<‖poissonVirtualNoise h M A i s t‖} ≤ ENNReal.ofReal (2*h*M/n) := by
  let I := Option {q : ℚ // (q:ℝ)∈Icc 0 h}
  let d : I→ℝ := fun j => j.elim 0 (fun q => (q.val:ℝ))
  let m := poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability _ _
  let R (S : Finset I) : Set (PoissonRectangleSample (CheapPhysicalOffer n)) :=
    {s | ∃ j∈S, ε≤‖poissonVirtualNoise h M A i s (d j)‖}
  let V : Set (PoissonRectangleSample (CheapPhysicalOffer n)) :=
    {s | ∃ t∈Icc 0 h, ε<‖poissonVirtualNoise h M A i s t‖}
  have hsub : V ⊆ ⋃ S : Finset I,R S := by
    rintro s ⟨a,ha,hv⟩
    rcases lt_or_eq_of_le ha.1 with ha0|ha0
    · obtain ⟨q,hq,hqa,hz⟩ := poissonVirtualNoise_left_rational hn hK hh hM A hA i s ha ha0 hv
      let j : I := some ⟨q,hq.le,hqa.le.trans ha.2⟩
      exact mem_iUnion.mpr ⟨{j},j,Finset.mem_singleton_self _,hz.le⟩
    · subst a
      exact mem_iUnion.mpr ⟨{none},none,Finset.mem_singleton_self _,hv.le⟩
  have hMon : Monotone R := by
    intro S T hST s hs
    obtain ⟨j,hj,hz⟩ := hs
    exact ⟨j,hST hj,hz⟩
  have hb (S : Finset I) : ENNReal.ofReal (ε^2)*m (R S) ≤ ENNReal.ofReal (2*h*M/n) := by
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    let τ : Fin (Fintype.card S)→ℝ := fun j => d (e j).val
    have he : R S =
        {s | ∃ j : Fin (Fintype.card S), ε≤‖poissonVirtualNoise h M A i s (τ j)‖} := by
      ext s
      constructor
      · rintro ⟨j,hj,hz⟩
        refine ⟨e.symm ⟨j,hj⟩,?_⟩
        simpa [τ] using hz
      · rintro ⟨j,hj⟩
        exact ⟨(e j).val,(e j).prop,hj⟩
    have H := actualPoissonVirtual_measurable_rule_grid_error hn hK hh hM A hA i τ hε
    have HR : ε^2*m.real (R S)≤2*h*M/n := by
      rw [he]
      exact H
    have HO := ENNReal.ofReal_le_ofReal HR
    rw [ENNReal.ofReal_mul (sq_nonneg ε),Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at HO
    exact HO
  change _ * m V ≤ _
  calc
    _ ≤ ENNReal.ofReal (ε^2)*m (⋃ S,R S) := mul_le_mul_left' (measure_mono hsub) _
    _ = ⨆ S, ENNReal.ofReal (ε^2)*m (R S) := by rw [hMon.measure_iUnion,ENNReal.mul_iSup]
    _ ≤ _ := iSup_le hb

#print axioms actualPoissonVirtual_measurable_rule_uniform_error
#print axioms poissonVirtualNoise_left_continuous
end AABFluid
