import ASEP1DPhysicalGapGeneratorIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem realLp_difference_norm {α:Type*} [MeasurableSpace α] (μ:Measure α) (f g:α→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ):
    ‖hf.toLp f-hg.toLp g‖^2=∫a,(f a-g a)^2 ∂μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),MemLp.coeFn_toLp hf,MemLp.coeFn_toLp hg] with a h1 h2 h3
  rw [h1]
  change inner ℝ (hf.toLp f a-hg.toLp g a) (hf.toLp f a-hg.toLp g a)=_
  rw [h2,h3]
  simp [pow_two]
theorem boundedRealLp_eventuallyLimit {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:ℕ→α→ℝ) (g:α→ℝ) (hf:∀n,Measurable (f n)) (hg:Measurable g)
    (C D:ℝ) (hC:∀n a,|f n a|≤C) (hD:∀a,|g a|≤D)
    (hE:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,f n a=g a):
    let F:=fun n=>MemLp.toLp (f n) (MemLp.of_bound (hf n).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC n a) : MemLp (f n) 2 μ)
    let G:=MemLp.toLp g (MemLp.of_bound hg.stronglyMeasurable.aestronglyMeasurable D (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hD a) : MemLp g 2 μ)
    Tendsto F atTop (𝓝 G):=by
  dsimp only
  let H:=fun n a=>(f n a-g a)^2
  have hM(n:ℕ):AEStronglyMeasurable (H n) μ:=((hf n).sub hg |>.pow_const 2).stronglyMeasurable.aestronglyMeasurable
  have hB(n:ℕ):∀ᵐa∂μ,‖H n a‖≤(C+D)^2:=Eventually.of_forall fun a=>by
    unfold H;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC n a) (hD a))) 2
  have hL:∀ᵐa∂μ,Tendsto (fun n=>H n a) atTop (𝓝 0):=by
    filter_upwards [hE] with a ha
    exact tendsto_const_nhds.congr' (ha.mono fun n hn=>by change 0=(f n a-g a)^2;rw [hn,sub_self];norm_num)
  have hI:=tendsto_integral_of_dominated_convergence (fun _=>(C+D)^2) hM (integrable_const _) hB hL
  simp only [integral_zero] at hI
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hI (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  have Hn:=hN n hn
  rw [Real.dist_eq,sub_zero] at Hn
  have hnon:0≤∫a,H n a ∂μ:=integral_nonneg fun a=>sq_nonneg _
  rw [abs_of_nonneg hnon] at Hn
  apply lt_of_not_ge
  intro he
  have hsq:= (sq_le_sq₀ hε.le (norm_nonneg _)).mpr he
  rw [realLp_difference_norm] at hsq
  exact (not_le_of_gt Hn) hsq
#print axioms realLp_difference_norm
#print axioms boundedRealLp_eventuallyLimit
end
end ASEP1D
