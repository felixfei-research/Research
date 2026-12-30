import ASEP1DLabReversePairGlobal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

def boundedConditional {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (f:Ω→ℝ) (K:ℝ):Ω→ℝ:=
    fun ω=>max (-K) (min K (@condExp Ω ℝ m m0 _ _ _ μ f ω))

theorem boundedConditional_measurable {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (f:Ω→ℝ) (K:ℝ):
    @Measurable Ω ℝ m _ (@boundedConditional Ω m0 m μ f K):=by
  unfold boundedConditional
  exact measurable_const.max (measurable_const.min (stronglyMeasurable_condExp (m:=m) (m₀:=m0) (μ:=μ)).measurable)

theorem boundedConditional_bound {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (f:Ω→ℝ) (K:ℝ) (hK:0≤K) (ω:Ω):
    |@boundedConditional Ω m0 m μ f K ω|≤K:=by
  unfold boundedConditional
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem boundedConditional_exactAE {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (hm:m≤m0)
    (μ:@Measure Ω m0) [IsFiniteMeasure μ] (f:Ω→ℝ) (hf:Integrable f μ) (K:ℝ) (hK:∀ω,|f ω|≤K):
    @boundedConditional Ω m0 m μ f K=ᵐ[μ] @condExp Ω ℝ m m0 _ _ _ μ f:=by
  letI : MeasurableSpace Ω := m0
  have H0:=condExp_mono (m:=m) (integrable_const (-K:ℝ)) hf (Eventually.of_forall fun x=>(abs_le.mp (hK x)).1)
  have H1:=condExp_mono (m:=m) hf (integrable_const K) (Eventually.of_forall fun x=>(abs_le.mp (hK x)).2)
  rw [condExp_const hm (-K)] at H0
  rw [condExp_const hm K] at H1
  filter_upwards [H0,H1] with ω hω0 hω1
  change -K≤@condExp Ω ℝ m m0 _ _ _ μ f ω at hω0
  change @condExp Ω ℝ m m0 _ _ _ μ f ω≤K at hω1
  unfold boundedConditional
  rw [min_eq_right hω1,max_eq_right hω0]

theorem boundedConditional_orthogonal {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (hm:m≤m0)
    (μ:@Measure Ω m0) [IsFiniteMeasure μ] (f:Ω→ℝ) (hf:Integrable f μ) (K:ℝ) (hK:∀ω,|f ω|≤K)
    (G:Ω→ℝ) (hG:@StronglyMeasurable Ω ℝ _ m G) (C:ℝ) (hC:∀ω,|G ω|≤C):
    (∫ω,(f ω-@boundedConditional Ω m0 m μ f K ω)*G ω ∂μ)=0:=by
  letI : MeasurableSpace Ω := m0
  let d:=@boundedConditional Ω m0 m μ f K
  let h:=fun ω=>f ω-d ω
  have hd:Integrable d μ:=integrable_condExp.congr (boundedConditional_exactAE m hm μ f hf K hK).symm
  have hh:Integrable h μ:=hf.sub hd
  have h0(A:Set Ω)(hA:@MeasurableSet Ω m A):(∫ω in A,h ω ∂μ)=0:=by
    have H:=setIntegral_condExp (μ:=μ) (f:=f) (s:=A) hm hf hA
    have hdE:d=ᵐ[μ] @condExp Ω ℝ m m0 _ _ _ μ f:=boundedConditional_exactAE m hm μ f hf K hK
    rw [←integral_congr_ae (ae_restrict_of_ae hdE)] at H
    change (∫ω in A,f ω-d ω ∂μ)=0
    rw [integral_sub hf.integrableOn hd.integrableOn,←H,sub_self]
  have hGH:Integrable (fun ω=>G ω*h ω) μ:=hh.bdd_mul' (hG.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hC ω)
  have H:=actualPalmIntegrablePastMultiplierZero hm μ h hh h0 G hG hGH
  simpa [h,d,mul_comm] using H
#print axioms boundedConditional_measurable
#print axioms boundedConditional_bound
#print axioms boundedConditional_exactAE
#print axioms boundedConditional_orthogonal
end
end ASEP1D
