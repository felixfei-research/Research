import CriticalRange.ActualUniformBallSmoothing
import CriticalRange.OccupationJointLaw
import CriticalRange.OrderedFactorialMoments

/-! A direct Tonelli proof of the smoothed moment bound from actual
anchored volumes. Weighting by one smoothing kernel chooses the actual
anchor; when its support contains a spatial point, the smoothed
occupation there is at most the occupation of the doubled ball at
that anchor. The product probability of the anchor event is literal. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

theorem actual_ball_smoothed_power_le_anchored_ball_power
    (d : ℕ) (μ : Measure (CriticalSpatial d)) [SFinite μ]
    {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    (∫⁻ z, (actualBallSmoothedDensity d μ ε z)^(m+1) ∂volume) ≤
      ((criticalBallVolume d ε)⁻¹)^m *
        ∫⁻ w, (μ (Metric.ball w (2*ε)))^m ∂μ := by
  let f := actualBallSmoothedDensity d μ ε
  let V := criticalBallVolume d ε
  let k := actualUniformBallKernel d ε
  let C : CriticalSpatial d → ℝ≥0∞ := fun w => μ (Metric.ball w (2*ε))/V
  have hf : Measurable f := actual_ball_smoothed_measurable d μ ε
  have hk := actual_uniform_ball_kernel_measurable d ε
  have hv (w : CriticalSpatial d) : Measurable (fun z => k (z,w)) :=
    hk.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun w : CriticalSpatial d => μ (Metric.ball w (2*ε))) := by
    have h := critical_measurable_centered_ball_lintegral d μ (fun _ => 1) measurable_const (2*ε)
    simpa only [setLIntegral_const,one_mul] using h
  have hlocal (z w : CriticalSpatial d) (hw : dist z w < ε) : f z ≤ C w := by
    rw [show f z = μ (Metric.ball z ε)/V from actual_ball_smoothed_mass_ratio d μ ε z]
    apply ENNReal.div_le_div_right
    apply measure_mono
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    exact (dist_triangle y z w).trans_lt (by linarith)
  calc
    _ = ∫⁻ z, (f z)^m*f z ∂volume := by simp only [pow_succ,f]
    _ = ∫⁻ w, ∫⁻ z, (f z)^m*k (z,w) ∂volume ∂μ :=
      actual_ball_smoothed_weighted d μ ε (fun z => (f z)^m) (hf.pow_const m)
    _ ≤ ∫⁻ w, ∫⁻ z, (C w)^m*k (z,w) ∂volume ∂μ := by
      refine lintegral_mono (fun w => lintegral_mono (fun z => ?_))
      by_cases hz : dist z w < ε
      · exact mul_le_mul_right' (pow_le_pow_left' (hlocal z w hz) m) _
      · simp [k,actualUniformBallKernel,hz]
    _ = ∫⁻ w, (C w)^m ∂μ := by
      apply lintegral_congr
      intro w
      rw [lintegral_const_mul _ (hv w)]
      change (C w)^m * (∫⁻ z, actualUniformBallKernel d ε (z,w) ∂volume) = (C w)^m
      rw [actual_uniform_ball_kernel_mass d hε,mul_one]
    _ = _ := by
      simp only [C,div_eq_mul_inv,mul_pow]
      rw [lintegral_mul_const _ (hm.pow_const m),mul_comm]

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

def actualAnchorBallEvent {d m : ℕ} (x : Ω × T → CriticalSpatial d)
    (a : T) (t : Fin m → T) (r : ℝ) : Set Ω :=
  {ω | ∀ i, dist (x (ω,t i)) (x (ω,a)) < r}

theorem actual_anchor_ball_event_measurable {d m : ℕ} (x : Ω × T → CriticalSpatial d)
    (hx : Measurable x) (a : T) (t : Fin m → T) (r : ℝ) :
    MeasurableSet (actualAnchorBallEvent x a t r) := by
  have hB : actualAnchorBallEvent x a t r =
      ⋂ i, {ω | dist (x (ω,t i)) (x (ω,a)) < r} := by
    ext ω
    simp only [actualAnchorBallEvent,mem_setOf_eq,mem_iInter]
  rw [hB]
  refine MeasurableSet.iInter (fun i => measurableSet_lt ?_ measurable_const)
  exact (hx.comp (measurable_id.prodMk measurable_const)).dist
    (hx.comp (measurable_id.prodMk measurable_const))

theorem actual_anchor_ball_joint_measurable {d m : ℕ} (x : Ω × T → CriticalSpatial d)
    (hx : Measurable x) (a : T) (r : ℝ) :
    MeasurableSet {p : Ω × (Fin m → T) | p.1 ∈ actualAnchorBallEvent x a p.2 r} := by
  have hB : {p : Ω × (Fin m → T) | p.1 ∈ actualAnchorBallEvent x a p.2 r} =
      ⋂ i, {p : Ω × (Fin m → T) | dist (x (p.1,p.2 i)) (x (p.1,a)) < r} := by
    ext p
    simp only [actualAnchorBallEvent,mem_setOf_eq,mem_iInter]
  rw [hB]
  refine MeasurableSet.iInter (fun i => measurableSet_lt ?_ measurable_const)
  exact (hx.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).dist
    (hx.comp (measurable_fst.prodMk measurable_const))

/-- No independence of process values is used in this equality: the
only product of measures here concerns the sampled parameter tuple. -/
theorem actual_anchor_ball_power_eq_tuple_mass {d : ℕ} (ν : Measure T)
    [IsProbabilityMeasure ν] (x : Ω × T → CriticalSpatial d) (hx : Measurable x)
    (m : ℕ) (a : T) (r : ℝ) (ω : Ω) :
    (occupationOf ν x ω (Metric.ball (x (ω,a)) r))^m =
      (Measure.pi fun _ : Fin m => ν) {t | ω∈actualAnchorBallEvent x a t r} := by
  let U := (fun t => x (ω,t)) ⁻¹' Metric.ball (x (ω,a)) r
  have hf : Measurable (fun t => x (ω,t)) := hx.comp measurable_prodMk_left
  have hU : {t : Fin m → T | ω∈actualAnchorBallEvent x a t r} =
      Set.univ.pi (fun _ => U) := by
    ext t
    simp only [actualAnchorBallEvent,mem_setOf_eq,Set.mem_pi,mem_univ,true_implies,
      U,mem_preimage,Metric.mem_ball]
  rw [occupationOf,Measure.map_apply hf measurableSet_ball,hU,Measure.pi_pi]
  simp [U]

/-- After taking actual expectations, parameter-product Tonelli
places the exact anchored finite event under the actual process law. -/
theorem actual_anchor_ball_power_eq_integrated_probability {d : ℕ}
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (x : Ω × T → CriticalSpatial d) (hx : Measurable x)
    (m : ℕ) (a : T) (r : ℝ) :
    (∫⁻ ω, (occupationOf ν x ω (Metric.ball (x (ω,a)) r))^m ∂P) =
      ∫⁻ t : Fin m → T, P (actualAnchorBallEvent x a t r) ∂(Measure.pi fun _ => ν) := by
  let S := {p : Ω × (Fin m → T) | p.1∈actualAnchorBallEvent x a p.2 r}
  let νm := Measure.pi fun _ : Fin m => ν
  have hS : MeasurableSet S := actual_anchor_ball_joint_measurable x hx a r
  have hsi (ω : Ω) : MeasurableSet {t | ω∈actualAnchorBallEvent x a t r} :=
    measurable_prodMk_left hS
  have hm : Measurable (S.indicator (1 : Ω × (Fin m → T) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  calc
    _ = ∫⁻ ω, ∫⁻ t, S.indicator (1 : Ω × (Fin m → T) → ℝ≥0∞) (ω,t) ∂νm ∂P := by
      apply lintegral_congr
      intro ω
      rw [actual_anchor_ball_power_eq_tuple_mass ν x hx m a r ω,
        ← lintegral_indicator_one (μ:=νm) (hsi ω)]
      apply lintegral_congr
      intro t
      by_cases h : ω∈actualAnchorBallEvent x a t r <;> simp [S,h]
    _ = ∫⁻ t, ∫⁻ ω, S.indicator (1 : Ω × (Fin m → T) → ℝ≥0∞) (ω,t) ∂P ∂νm :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      rw [← lintegral_indicator_one (μ:=P) (actual_anchor_ball_event_measurable x hx a t r)]
      apply lintegral_congr
      intro ω
      by_cases h : ω∈actualAnchorBallEvent x a t r <;> simp [S,h]

/-- The exact smoothed factorial moment once the anchored event has
the ordered kernel bound and that kernel has the specified integral
row. The finite-event premise is isolated for the actual SLND proof. -/
theorem actual_smoothed_factorial_from_ordered_anchor_event {d : ℕ}
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (x : Ω × T → CriticalSpatial d) (hx : Measurable x)
    {ε : ℝ} (hε : 0<ε) (m : ℕ)
    (q : T → T → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) (A : ℝ≥0∞)
    (hrow : ∀ a, (∫⁻ t, q a t ∂ν) ≤ A)
    (hjoint : ∀ (a : T) (t : Fin m → T),
      P (actualAnchorBallEvent x a t (2*ε)) ≤ orderedEnvelope q m [a] t) :
    (∫⁻ ω, ∫⁻ z, (actualBallSmoothedDensity d (occupationOf ν x ω) ε z)^(m+1)
        ∂volume ∂P) ≤
      (m.factorial:ℝ≥0∞)*((criticalBallVolume d ε)⁻¹*A)^m := by
  let G : Ω → CriticalSpatial d → ℝ≥0∞ := fun ω w =>
    (occupationOf ν x ω (Metric.ball w (2*ε)))^m
  let D := ((criticalBallVolume d ε)⁻¹)^m
  have hg : Measurable (Function.uncurry G) := by
    simpa only [G,Function.uncurry,Metric.emetric_ball] using
      (measurable_occupation_ball ν hx (ENNReal.ofReal (2*ε))).pow_const m
  have hg' : Measurable (fun p : Ω × T => G p.1 (x p)) :=
    hg.comp (measurable_fst.prodMk hx)
  have hmap (ω : Ω) : (∫⁻ w, G ω w ∂occupationOf ν x ω) =
      ∫⁻ a, G ω (x (ω,a)) ∂ν :=
    lintegral_map (hg.comp measurable_prodMk_left) (hx.comp measurable_prodMk_left)
  have hp (a : T) : (∫⁻ ω, G ω (x (ω,a)) ∂P) ≤ (m.factorial:ℝ≥0∞)*A^m := by
    change (∫⁻ ω, (occupationOf ν x ω (Metric.ball (x (ω,a)) (2*ε)))^m ∂P) ≤ _
    rw [actual_anchor_ball_power_eq_integrated_probability P ν x hx m a (2*ε)]
    exact (lintegral_mono (hjoint a)).trans (single_anchor_factorial_product ν q hq hrow m a)
  calc
    _ ≤ ∫⁻ ω, D*(∫⁻ w, G ω w ∂occupationOf ν x ω) ∂P := by
      refine lintegral_mono (fun ω => ?_)
      letI : IsProbabilityMeasure (occupationOf ν x ω) :=
        Measure.isProbabilityMeasure_map (hx.comp measurable_prodMk_left).aemeasurable
      exact actual_ball_smoothed_power_le_anchored_ball_power d (occupationOf ν x ω) hε m
    _ = ∫⁻ ω, D*(∫⁻ a, G ω (x (ω,a)) ∂ν) ∂P := lintegral_congr (fun ω => by rw [hmap])
    _ = D * ∫⁻ ω, ∫⁻ a, G ω (x (ω,a)) ∂ν ∂P :=
      lintegral_const_mul _ hg'.lintegral_prod_right'
    _ = D * ∫⁻ a, ∫⁻ ω, G ω (x (ω,a)) ∂P ∂ν := by
      rw [lintegral_lintegral_swap hg'.aemeasurable]
    _ ≤ D * ∫⁻ _ : T, (m.factorial:ℝ≥0∞)*A^m ∂ν :=
      mul_le_mul_left' (lintegral_mono hp) D
    _ = _ := by
      simp only [lintegral_const,measure_univ,mul_one,D,mul_pow]
      ac_rfl

end
end CriticalRange
