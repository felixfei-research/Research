import ASEP1DL1TestBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem clipping_weakL1_recover {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (w:ℕ→Lp ℝ 2 μ) (K:ℝ) (hK:0≤K)
    (hU:∀n,(∫x,|U n x|^(3/2:ℝ)∂μ)≤K)
    (hW:∀i v,Tendsto (fun n=>inner ℝ v (clipLp μ i (U n))) atTop (𝓝 (inner ℝ v (w i)))):
    ∃d:Lp ℝ 1 μ,∀f:α→ℝ,Measurable f→∀C:ℝ,(∀x,|f x|≤C)→
      Tendsto (fun n=>∫x,f x*U n x∂μ) atTop (𝓝 (∫x,f x*d x∂μ)):=by
  obtain ⟨d,hd⟩:=cauchySeq_tendsto_of_complete (clipping_weakLimits_cauchy μ U w K hK hU hW)
  refine ⟨d,fun f hf C hC=>?_⟩
  have hC0:0≤C:=by
    letI:Nonempty α:=μ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC (Classical.choice inferInstance))
  have e(i:ℕ):(∫x,f x*lp2to1 μ (w i) x∂μ)=∫x,f x*w i x∂μ:=by
    apply integral_congr_ae
    filter_upwards [lp2to1_ae μ (w i)] with x hx
    rw [hx]
  have E:=boundedTest_LpOne_tendsto μ _ d hd f hf C hC
  simp_rw [e] at E
  rw [Metric.tendsto_atTop] at E ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=E (ε/3) (by positivity)
  obtain ⟨J,hJ⟩:=exists_nat_gt (3*C*K/ε)
  let i:=max N J
  have hi:dist (∫x,f x*w i x∂μ) (∫x,f x*d x∂μ)<ε/3:=hN i (le_max_left _ _)
  have hg:=weakL2_boundedTest μ (fun n=>clipLp μ i (U n)) (w i) (hW i) f hf C hC
  rw [Metric.tendsto_atTop] at hg
  obtain ⟨M,hM⟩:=hg (ε/3) (by positivity)
  have hT:C*(K/((i:ℝ)+1))<ε/3:=by
    have hj:3*C*K/ε<(i:ℝ)+1:=lt_of_lt_of_le hJ (by exact_mod_cast Nat.le_succ_of_le (le_max_right N J))
    rw [div_lt_iff₀ hε] at hj
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨M,fun n hn=>?_⟩
  have hD:dist (∫x,f x*U n x∂μ) (∫x,f x*clipLp μ i (U n) x∂μ)≤C*(K/((i:ℝ)+1)):=by
    rw [Real.dist_eq]
    apply (boundedTest_diff_bound μ _ _ f ((Lp.memLp (U n)).integrable (by norm_num)) ((Lp.memLp (clipLp μ i (U n))).integrable (by norm_num)) hf C hC).trans
    exact mul_le_mul_of_nonneg_left (clipLp_tail μ i (U n) K (hU n)) hC0
  calc
    _ ≤ dist (∫x,f x*U n x∂μ) (∫x,f x*clipLp μ i (U n) x∂μ)+
           dist (∫x,f x*clipLp μ i (U n) x∂μ) (∫x,f x*d x∂μ):=dist_triangle _ _ _
    _ ≤ dist (∫x,f x*U n x∂μ) (∫x,f x*clipLp μ i (U n) x∂μ)+
           (dist (∫x,f x*clipLp μ i (U n) x∂μ) (∫x,f x*w i x∂μ)+dist (∫x,f x*w i x∂μ) (∫x,f x*d x∂μ)):=add_le_add_left (dist_triangle _ _ _) _
    _ < ε:=by linarith [hM n hn]
theorem L2_uniform_rpow_weakL1_subsequence {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (K:ℝ) (hK:0≤K)
    (hU:∀n,(∫x,|U n x|^(3/2:ℝ)∂μ)≤K):
    ∃d:Lp ℝ 1 μ,∃φ:ℕ→ℕ,StrictMono φ∧∀f:α→ℝ,Measurable f→∀C:ℝ,(∀x,|f x|≤C)→
      Tendsto (fun n=>∫x,f x*U (φ n) x∂μ) atTop (𝓝 (∫x,f x*d x∂μ)):=by
  obtain ⟨w,φ,hφ,hW⟩:=realHilbert_countableWeakSubsequence (G:=fun _=>Lp ℝ 2 μ) (fun n i=>clipLp μ i (U n)) (fun i=>((i:ℝ)+1)^2) (fun i=>by positivity) (fun n i=>clipLp_bound μ i (U n))
  obtain ⟨d,hd⟩:=clipping_weakL1_recover μ (U ∘ φ) w K hK (fun n=>hU _) hW
  exact ⟨d,φ,hφ,hd⟩
#print axioms clipping_weakL1_recover
#print axioms L2_uniform_rpow_weakL1_subsequence
end
end ASEP1D
