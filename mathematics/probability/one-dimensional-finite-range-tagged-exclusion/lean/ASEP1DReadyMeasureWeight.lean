import ASEP1DLeftVacancyFrontDeterministicReady
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem readyMeasure_weightIntegral {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) [IsFiniteMeasure μ] (f:α→β) (hf:Measurable f) (E:Set β) (hE:MeasurableSet E)
    (M:ℕ) (R:ℕ→Set α) (hR:∀k,MeasurableSet (R k)) (c:ℝ) (hc:0<c)
    (hBound:∀C:Set β,MeasurableSet C→ μ.real (f⁻¹'(E∩C))≤c*∑k∈Finset.range (M+1),μ.real (f⁻¹'(E∩C)∩R k))
    (g:β→ℝ) (hg:Measurable g) (hg0:∀b,0≤g b) (hgI:Integrable g (Measure.map f μ)):
    (∫a in f⁻¹'E,g (f a)∂μ)≤c*∑k∈Finset.range (M+1),∫a in R k,g (f a)∂μ:=by
  let P:=f⁻¹'E
  let ν:=Measure.map f (μ.restrict P)
  let η:=fun k=>Measure.map f (μ.restrict (R k))
  have hP:MeasurableSet P:=hf hE
  have hη:∀k,η k≤Measure.map f μ:=fun k=>Measure.map_mono Measure.restrict_le_self hf
  have hν:ν≤Measure.map f μ:=Measure.map_mono Measure.restrict_le_self hf
  have hDom:ν≤(ENNReal.ofReal c) • ∑k∈Finset.range (M+1),η k:=by
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.smul_apply,Measure.finset_sum_apply]
    simp only [smul_eq_mul]
    let I:=Finset.range (M+1)
    have hL:ν C=μ (f⁻¹'(E∩C)):=by
      unfold ν P
      rw [Measure.map_apply hf hC,Measure.restrict_apply (hf hC),Set.preimage_inter,Set.inter_comm]
    have hR':∀k,η k C=μ (f⁻¹'C∩R k):=by intro k;unfold η;rw [Measure.map_apply hf hC,Measure.restrict_apply (hf hC)]
    have hFinite:∀k∈I,η k C≠⊤:=fun k hk=>by rw [hR'];exact measure_ne_top μ _
    have hSum:∑k∈I,η k C≠⊤:=ENNReal.sum_ne_top.mpr hFinite
    apply (ENNReal.toReal_le_toReal (by rw [hL];exact measure_ne_top μ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSum)).mp
    rw [hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_sum hFinite]
    change μ.real (f⁻¹'(E∩C))≤c*∑k∈I,(η k C).toReal
    apply (hBound C hC).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Finset.sum_le_sum
    intro k hk
    rw [hR']
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr (measure_mono (by intro a ha;exact ⟨ha.1.2,ha.2⟩))
  have hI:∀k,Integrable g (η k):=fun k=>hgI.mono_measure (hη k)
  have hSumI:Integrable g (∑k∈Finset.range (M+1),η k):=integrable_finset_sum_measure.mpr fun k hk=>hI k
  have hScaleI:Integrable g ((ENNReal.ofReal c) • ∑k∈Finset.range (M+1),η k):=(integrable_smul_measure (by positivity:ENNReal.ofReal c≠0) ENNReal.ofReal_ne_top).mpr hSumI
  have H:=integral_mono_measure hDom (Eventually.of_forall hg0) hScaleI
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul,integral_finset_sum_measure (fun k hk=>hI k)] at H
  unfold ν η P at H
  rw [integral_map hf.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable] at H
  simp_rw [integral_map hf.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable] at H
  exact H
#print axioms readyMeasure_weightIntegral
end
end ASEP1D
