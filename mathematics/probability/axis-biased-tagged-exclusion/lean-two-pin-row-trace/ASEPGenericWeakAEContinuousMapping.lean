import ASEPGenericJ1CadlagBorel
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepLipschitzInfEnvelopeLimitAt {E:Type*}[PseudoMetricSpace E](f:E→ℝ)(B:ℝ)(hB:∀x,|f x|≤B)(x:E)(hf:ContinuousAt f x):
    Tendsto (fun n:ℕ=>asepLipschitzInfEnvelope f n x) atTop (𝓝 (f x)):=by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩:∃δ>0,∀y:E,dist y x<δ→dist (f y) (f x)<ε/2:=
    (Metric.continuousAt_iff.mp hf) (ε/2) (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_ge (2*B/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn':2*B/δ≤(n:ℝ):=hN.trans (by exact_mod_cast hn)
  have hlow:f x-ε/2≤asepLipschitzInfEnvelope f n x:=by
    unfold asepLipschitzInfEnvelope
    have hs:(Set.range fun y:E=>f y+(n:ℝ)*dist x y).Nonempty:=⟨_,⟨x,rfl⟩⟩
    apply le_csInf hs
    rintro a ⟨y,rfl⟩
    by_cases hy:dist y x<δ
    · have h:=Hδ y hy
      rw [Real.dist_eq] at h
      linarith [neg_abs_le (f y-f x),mul_nonneg (Nat.cast_nonneg n) (dist_nonneg (x:=x) (y:=y))]
    · have h:=mul_le_mul_of_nonneg_left (le_of_not_gt hy) (Nat.cast_nonneg n:0≤(n:ℝ))
      rw [dist_comm y x] at h
      have H:2*B≤(n:ℝ)*δ:=(div_le_iff₀ hδ).mp hn'
      linarith [(abs_le.mp (hB y)).1,(abs_le.mp (hB x)).2]
  have hhi:asepLipschitzInfEnvelope f n x≤f x:=(asepLipschitzInfEnvelopeBounded f B hB n x).2
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hhi)]
  linarith
theorem asepLipschitzInfEnvelopeIntegralAELimit {E:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E]
    (μ:Measure E)[IsProbabilityMeasure μ](f:E→ℝ)(hf:∀ᵐx∂μ,ContinuousAt f x)(B:ℝ)(hB:∀x,|f x|≤B):
    Tendsto (fun n:ℕ=>∫x,asepLipschitzInfEnvelope f n x ∂μ) atTop (𝓝 (∫x,f x ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro n;exact (asepLipschitzInfEnvelopeLipschitz f B hB n).continuous.measurable.aestronglyMeasurable
  · exact integrable_const B
  · intro n
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨(asepLipschitzInfEnvelopeBounded f B hB n x).1,(asepLipschitzInfEnvelopeBounded f B hB n x).2.trans (abs_le.mp (hB x)).2⟩
  · exact hf.mono fun x hx=>asepLipschitzInfEnvelopeLimitAt f B hB x hx
theorem asepGenericProbabilityWeakAEContinuousTest {E α:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E]
    (l:Filter α)(μ:α→ProbabilityMeasure E)(ν:ProbabilityMeasure E)(H:Tendsto μ l (𝓝 ν))
    (f:E→ℝ)(hf:Measurable f)(hC:∀ᵐx∂(ν:Measure E),ContinuousAt f x)(B:ℝ)(hB:∀x,|f x|≤B):
    Tendsto (fun a=>∫x,f x ∂(μ a:Measure E)) l (𝓝 (∫x,f x ∂(ν:Measure E))) :=by
  have hBn(x:E):|-(f x)|≤B:=by simpa using hB x
  have h1:=asepLipschitzInfEnvelopeIntegralAELimit (ν:Measure E) f hC B hB
  have h2:=asepLipschitzInfEnvelopeIntegralAELimit (ν:Measure E) (fun x=>-f x) (hC.mono fun x hx=>hx.neg) B hBn
  have HB:∀g:E→ℝ,∀L:NNReal,LipschitzWith L g→(∀x,|g x|≤B)→Tendsto (fun a=>∫x,g x ∂(μ a:Measure E)) l (𝓝 (∫x,g x ∂(ν:Measure E))):=by
    intro g L hg hb
    let G:BoundedContinuousFunction E ℝ:=⟨⟨g,hg.continuous⟩,⟨2*B,fun x y=>by rw [Real.dist_eq];exact (abs_sub _ _).trans (by linarith [hb x,hb y])⟩⟩
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H) G
  have hLower(n:ℕ):Tendsto (fun a=>∫x,asepLipschitzInfEnvelope f n x ∂(μ a:Measure E)) l
      (𝓝 (∫x,asepLipschitzInfEnvelope f n x ∂(ν:Measure E))):=
    HB _ n (asepLipschitzInfEnvelopeLipschitz f B hB n) (fun x=>abs_le.mpr ⟨(asepLipschitzInfEnvelopeBounded f B hB n x).1,(asepLipschitzInfEnvelopeBounded f B hB n x).2.trans (abs_le.mp (hB x)).2⟩)
  have hUpper(n:ℕ):Tendsto (fun a=>∫x,asepLipschitzInfEnvelope (fun x=>-f x) n x ∂(μ a:Measure E)) l
      (𝓝 (∫x,asepLipschitzInfEnvelope (fun x=>-f x) n x ∂(ν:Measure E))):=
    HB _ n (asepLipschitzInfEnvelopeLipschitz (fun x=>-f x) B hBn n) (fun x=>abs_le.mpr ⟨(asepLipschitzInfEnvelopeBounded _ B hBn n x).1,(asepLipschitzInfEnvelopeBounded _ B hBn n x).2.trans (abs_le.mp (hBn x)).2⟩)
  have hMono(g:E→ℝ)(hg:Measurable g)(hgB:∀x,|g x|≤B)(n:ℕ)(a:α):
      (∫x,asepLipschitzInfEnvelope g n x ∂(μ a:Measure E))≤∫x,g x ∂(μ a:Measure E):=by
    have hI:Integrable (asepLipschitzInfEnvelope g n) (μ a:Measure E):=
      Integrable.of_bound (asepLipschitzInfEnvelopeLipschitz g B hgB n).continuous.measurable.aestronglyMeasurable B
      (Eventually.of_forall fun x=>abs_le.mpr ⟨(asepLipschitzInfEnvelopeBounded g B hgB n x).1,(asepLipschitzInfEnvelopeBounded g B hgB n x).2.trans (abs_le.mp (hgB x)).2⟩)
    exact integral_mono hI (Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hgB)) (fun x=>(asepLipschitzInfEnvelopeBounded g B hgB n x).2)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n,hn⟩:∃n:ℕ,a<∫x,asepLipschitzInfEnvelope f n x ∂(ν:Measure E):=(h1.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hLower n).eventually (lt_mem_nhds hn)] with r hr
    exact hr.trans_le (hMono f hf hB n r)
  · intro a ha
    have hneg: -a<∫x,-f x ∂(ν:Measure E):=by rw [integral_neg];linarith
    obtain ⟨n,hn⟩:∃n:ℕ,-a<∫x,asepLipschitzInfEnvelope (fun x=>-f x) n x ∂(ν:Measure E):=(h2.eventually (lt_mem_nhds hneg)).exists
    filter_upwards [(hUpper n).eventually (lt_mem_nhds hn)] with r hr
    have H:=hr.trans_le (hMono (fun x=>-f x) hf.neg hBn n r)
    rw [integral_neg] at H
    linarith
theorem asepGenericProbabilityWeakAEContinuousMap {E F α:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E]
    [PseudoMetricSpace F][MeasurableSpace F][BorelSpace F]
    (l:Filter α)(μ:α→ProbabilityMeasure E)(ν:ProbabilityMeasure E)(H:Tendsto μ l (𝓝 ν))
    (f:E→F)(hf:Measurable f)(hC:∀ᵐx∂(ν:Measure E),ContinuousAt f x):
    Tendsto (fun a=>(μ a).map hf.aemeasurable) l (𝓝 (ν.map hf.aemeasurable)):=by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h:=asepGenericProbabilityWeakAEContinuousTest l μ ν H (fun x=>g (f x)) (g.continuous.measurable.comp hf)
    (hC.mono fun x hx=>g.continuous.continuousAt.comp hx) ‖g‖ (fun x=>BoundedContinuousFunction.norm_coe_le_norm g (f x))
  convert h using 1
  · congr 1
    funext a
    exact integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable
  · congr 1
    exact integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable
#print axioms asepGenericProbabilityWeakAEContinuousMap
#print axioms asepLipschitzInfEnvelopeLimitAt
#print axioms asepLipschitzInfEnvelopeIntegralAELimit
#print axioms asepGenericProbabilityWeakAEContinuousTest
end
end ASEPTwoPin
