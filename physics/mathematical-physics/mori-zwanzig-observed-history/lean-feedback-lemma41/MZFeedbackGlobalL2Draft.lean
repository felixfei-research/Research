import MZFeedbackDomainCompletionDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

set_option maxHeartbeats 1000000 in
theorem original_feedback_zero_input_L2
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    {g : H} {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ g 0 r q)
    (hr₂ : LocallyIntegrable (fun s => ‖r s‖^2) volume) :
    (∀ t≥0, ‖q t‖≤‖g‖) ∧
      ∃ p : L2, Causal p ∧ (∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), p t=r t) ∧
        ‖p‖≤‖g‖/Real.sqrt (2*ρ) := by
  obtain ⟨hq,hq0,hr,_,hp,hG⟩ := h
  have hzero : LocallyIntegrable (fun (s : ℝ) => ‖(0:E)‖^2) volume := by
    simpa using (show LocallyIntegrable (0 : ℝ → ℝ) volume from locallyIntegrable_zero)
  have hup (t : ℝ) (ht : 0≤t) :
      ‖q t‖^2+2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) ≤ ‖g‖^2 := by
    have he := original_feedback_history_energy_H2 U J hc h0 ρ t hρ ht g q r (fun _ => 0)
      hq hq0 hp hr locallyIntegrable_zero hr₂ hzero hG
    simpa using he
  have hb (t : ℝ) (ht : 0≤t) :
      (∫ s in (0:ℝ)..t, ‖r s‖^2) ≤ ‖g‖^2/(2*ρ) := by
    apply (le_div_iff₀ (by positivity : 0<2*ρ)).mpr
    nlinarith only [hup t ht,sq_nonneg ‖q t‖]
  refine ⟨?_,?_⟩
  · intro t ht
    have hs := intervalIntegral.integral_nonneg (μ := volume) ht (fun s _ => sq_nonneg ‖r s‖)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hup t ht,mul_nonneg (show 0≤2*ρ by positivity) hs]
  have hI : IntegrableOn (fun s => ‖r s‖^2) (Ioi 0) volume := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖g‖^2/(2*ρ)) 0
      (b:=id) ?_ tendsto_id ?_
    · intro t
      exact ((hr₂.integrableOn_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Ioc_subset_Icc_self)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      change (∫ x in (0:ℝ)..t, |‖r x‖^2|) ≤ _
      simpa only [abs_of_nonneg (sq_nonneg ‖r _‖)] using hb t ht
  have hbound : (∫ s in Ioi (0:ℝ), ‖r s‖^2)≤‖g‖^2/(2*ρ) := by
    exact le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hI (b:=id) tendsto_id)
      (Filter.Eventually.mono (eventually_ge_atTop (0:ℝ)) hb)
  let R := (Ioi (0:ℝ)).indicator r
  have hM : MemLp R 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hr.aestronglyMeasurable.indicator measurableSet_Ioi)).mpr
    have he : (fun t=>‖R t‖^2)=(Ioi (0:ℝ)).indicator (fun s => ‖r s‖^2) := by
      funext s
      by_cases hs : s∈Ioi (0:ℝ) <;> simp [R,hs]
    rw [he,integrable_indicator_iff measurableSet_Ioi]
    exact hI
  let p := hM.toLp R
  have hp : Causal p := by
    filter_upwards [hM.coeFn_toLp] with s hs hn
    rw [hs,show R s=0 from indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt.mpr hn.le) r]
  have hpr : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), p t=r t := by
    filter_upwards [Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hM.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioi] with s hs hn
    rw [hs,show R s=r s from indicator_of_mem hn r]
  refine ⟨p,hp,hpr,?_⟩
  have hP : ‖p‖^2 = ∫ s in Ioi (0:ℝ), ‖r s‖^2 := by
    rw [norm_sq_toLp R hM,← integral_indicator measurableSet_Ioi]
    congr 1
    funext s
    by_cases hs : s∈Ioi (0:ℝ) <;> simp [R,hs]
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [hP,div_pow,Real.sq_sqrt (by positivity : 0≤2*ρ)]
  exact hbound

omit [DecidableEq I] in
theorem feedback_projected_generator_domain_dense
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0) :
    ∃ v w : ℕ → H, (∀ n, InGeneratorGraph U (v n) (w n)) ∧
      Tendsto (fun n => feedbackOrthogonalProjection J (v n)) atTop (𝓝 g) := by
  let h : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  let v : ℕ → H := fun n => (h n)⁻¹ • primitive (feedbackOrbit U g) (h n)
  let w : ℕ → H := fun n => (h n)⁻¹ • (U (h n) g-g)
  have hh (n : ℕ) : 0<h n := by dsimp [h]; positivity
  have hhn : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Filter.Eventually.of_forall hh⟩
  refine ⟨v,w,?_,?_⟩
  · intro n
    have hg0 : InGeneratorGraph U (0:H) 0 := by
      unfold InGeneratorGraph
      simpa only [map_zero] using (hasDerivWithinAt_const (x:=0) (s:=Ici (0:ℝ)) (c:=(0:H)))
    simpa only [sub_zero] using generatorGraph_sub_smul U
      (feedback_semigroup_primitive_graph U hU hu h0 g (h n) (hh n).le) hg0 ((h n)⁻¹)
  · have he := (feedbackAverage_converges_continuous (feedbackOrbit U g)
      (feedbackOrbit_continuous U hU g) 0).comp hhn
    have he' : Tendsto v atTop (𝓝 g) := by simpa [feedbackAverage,feedbackOrbit,h0,primitive,v] using he
    have hf : feedbackOrthogonalProjection J g = g := by
      change g-J (J.toContinuousLinearMap.adjoint g)=g
      simp [hg]
    rw [← hf]
    exact (feedbackOrthogonalProjection J).continuous.continuousAt.tendsto.comp he'

#print axioms original_feedback_zero_input_L2
#print axioms feedback_projected_generator_domain_dense
end MZResidue
