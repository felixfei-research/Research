import MZFeedbackReadoutDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

set_option maxHeartbeats 1400000 in
theorem original_feedback_arbitrary_initial_zero_input
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ)
    (g : H) (hg : J.toContinuousLinearMap.adjoint g=0) :
    ∃ (q : ℝ →ᵇ H) (r : L2), Causal r ∧
      OriginalFeedbackHistory U J ρ g 0 r q ∧ ‖q‖≤‖g‖ ∧ ‖r‖≤‖g‖/Real.sqrt (2*ρ) := by
  obtain ⟨v,w,hvw,hgL⟩ := feedback_projected_generator_domain_dense U J hU hu h0 g hg
  let gn := fun n => feedbackOrthogonalProjection J (v n)
  have hx (n : ℕ) := original_feedback_dense_domain_zero_input U J hU hc hu h0 ρ hρ (hvw n)
  choose q r hr hr₂ using hx
  have hb (n : ℕ) := original_feedback_zero_input_L2 hρ hc h0 (hr n) (hr₂ n)
  choose hq hbp using hb
  choose p hp hpr hpn using hbp
  have hpH (n : ℕ) : OriginalFeedbackHistory U J ρ (gn n) 0 (p n) (q n) :=
    (hr n).readout_congr (feedback_lp_locally_integrable _) (Filter.EventuallyEq.symm (hpr n))
  let Q : ℕ → ℝ →ᵇ H := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => q n (max t 0)) ((hr n).1.comp (continuous_id.max continuous_const))
    ‖gn n‖ (fun t => hq n (max t 0) (le_max_right _ _))
  have hQn (n : ℕ) : ‖Q n‖≤‖gn n‖ := by
    apply (BoundedContinuousFunction.norm_le_of_nonempty).mpr
    intro t
    exact hq n (max t 0) (le_max_right _ _)
  have hQval (n : ℕ) (t : ℝ) (ht : 0≤t) : Q n t=q n t := by
    change q n (max t 0)=q n t
    rw [max_eq_left ht]
  have hs (n m : ℕ) := (hpH n).sub (hpH m)
  have hpHd (n m : ℕ) : OriginalFeedbackHistory U J ρ (gn n-gn m) 0 (p n-p m : L2) (q n-q m) := by
    apply (show OriginalFeedbackHistory U J ρ (gn n-gn m) 0
      ((p n : ℝ → E)-(p m : ℝ → E)) (q n-q m) by simpa only [sub_self] using hs n m).readout_congr
    · exact feedback_lp_locally_integrable _
    · exact (Lp.coeFn_sub (p n) (p m)).symm.filter_mono (ae_mono Measure.restrict_le_self)
  have hdist (n m : ℕ) : dist (Q n) (Q m)≤dist (gn n) (gn m) ∧
      dist (p n) (p m)≤dist (gn n) (gn m) / Real.sqrt (2*ρ) := by
    obtain ⟨h₁,p',hp',he',hn'⟩ := original_feedback_zero_input_L2 hρ hc h0 (hpHd n m)
      (feedback_lp_square_locally_integrable _)
    have he : p'=p n-p m := feedback_causal_L2_ext hp' (feedback_causal_L2_sub (hp n) (hp m)) he'
    refine ⟨?_,?_⟩
    · rw [dist_eq_norm,dist_eq_norm]
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro t
      change ‖(q n-q m) (max t 0)‖≤‖gn n-gn m‖
      exact h₁ _ (le_max_right _ _)
    · rwa [dist_eq_norm,dist_eq_norm,←he]
  have hgC := Metric.cauchySeq_iff.mp hgL.cauchySeq
  have hCQ : CauchySeq Q := Metric.cauchySeq_iff.mpr (fun ε hε => by
    obtain ⟨N,hN⟩ := hgC ε hε
    exact ⟨N,fun n hn m hm => (hdist n m).1.trans_lt (hN n hn m hm)⟩)
  have hCp : CauchySeq p := Metric.cauchySeq_iff.mpr (fun ε hε => by
    have hc' : 0<Real.sqrt (2*ρ) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N,hN⟩ := hgC (ε * Real.sqrt (2*ρ)) (mul_pos hε hc')
    exact ⟨N,fun n hn m hm => (hdist n m).2.trans_lt ((div_lt_iff₀ hc').mpr (hN n hn m hm))⟩)
  obtain ⟨Q₀,hQL⟩ := cauchySeq_tendsto_of_complete hCQ
  obtain ⟨p₀,hpL⟩ := cauchySeq_tendsto_of_complete hCp
  have hpC := (@isClosed_causal E _).mem_of_tendsto hpL (Filter.Eventually.of_forall hp)
  have hEval (t : ℝ) : Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)) :=
    BoundedContinuousFunction.continuous_eval_const.continuousAt.tendsto.comp hQL
  have hq0 : Q₀ 0=g := by
    apply tendsto_nhds_unique (hEval 0)
    apply hgL.congr
    intro n
    exact ((hQval n 0 le_rfl).trans (hr n).2.1).symm
  have hQorth (t : ℝ) : J.toContinuousLinearMap.adjoint (Q₀ t)=0 :=
    tendsto_nhds_unique
      (J.toContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp (hEval t))
      (tendsto_const_nhds.congr fun n => ((hr n).2.2.2.2.1 (max t 0)).symm)
  refine ⟨Q₀,p₀,hpC,⟨Q₀.continuous,hq0,feedback_lp_locally_integrable _,locallyIntegrable_zero,hQorth,?_⟩,
    le_of_tendsto_of_tendsto hQL.norm hgL.norm (Filter.Eventually.of_forall hQn),?_⟩
  · intro t ht
    let A : L2 →L[ℂ] E := weightedPrimitiveCLM 0 t (by norm_num)
    let j := J.toContinuousLinearMap
    have hpP : Tendsto (fun n=>primitive (p n : ℝ → E) t) atTop
        (𝓝 (primitive (p₀ : ℝ → E) t)) := by
      simpa only [Function.comp_def,A,feedback_prime_CLM_zero t ht] using A.continuous.continuousAt.tendsto.comp hpL
    have hQV : Tendsto (fun n => q n t) atTop (𝓝 (Q₀ t)) :=
      (hEval t).congr fun n=>hQval n t ht
    have hQP : Tendsto (fun n => primitive (q n) t) atTop (𝓝 (primitive Q₀ t)) := by
      apply (feedback_BCF_primitive_tendsto t ht Q Q₀ hQL).congr
      intro n
      unfold primitive
      apply intervalIntegral.integral_congr
      intro s hs
      exact hQval n s ((show s∈Icc (0:ℝ) t by simpa only [uIcc_of_le ht] using hs).1)
    have hrewrite (a : ℝ → H) (b : L2) (ha : Continuous a) :
      primitive (fun s=>a s+J (b s)) t=primitive a t+j (primitive (b : ℝ → E) t) := by
      exact primitive_add_observed J t ht a b ha
        (((feedback_lp_locally_integrable b).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hX : Tendsto (fun n=>primitive (q n) t+j (primitive (p n : ℝ → E) t)) atTop
        (𝓝 (primitive Q₀ t+j (primitive (p₀ : ℝ → E) t))) :=
      hQP.add (j.continuous.continuousAt.tendsto.comp hpP)
    have hY : Tendsto (fun n=>q n t - gn n + j ((ρ:ℂ) • primitive (p n : ℝ → E) t - primitive 0 t)) atTop
        (𝓝 (Q₀ t-g+j ((ρ:ℂ) • primitive (p₀ : ℝ → E) t - primitive 0 t))) :=
      (hQV.sub hgL).add (j.continuous.continuousAt.tendsto.comp
        ((hpP.const_smul (ρ:ℂ)).sub tendsto_const_nhds))
    rw [hrewrite Q₀ p₀ Q₀.continuous]
    exact (generatorGraph_closed U hU hc hu h0).mem_of_tendsto (hX.prodMk_nhds hY)
      (Filter.Eventually.of_forall fun n=>by
        have hi := (hpH n).2.2.2.2.2 t ht
        rw [hrewrite (q n) (p n) (hr n).1] at hi
        exact hi)
  · exact le_of_tendsto_of_tendsto hpL.norm (hgL.norm.div_const _) (Filter.Eventually.of_forall hpn)

#print axioms original_feedback_arbitrary_initial_zero_input
end MZResidue
