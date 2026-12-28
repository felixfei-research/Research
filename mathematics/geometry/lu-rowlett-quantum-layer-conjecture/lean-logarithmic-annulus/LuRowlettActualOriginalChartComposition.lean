import LuRowlettActualChartRegularity
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem chartMetricFromLog (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ) (γ r:ℝ)
    (hv:∀ᵐ w∂annulusMeasure,v (r • w)=conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w)):
    ∀ᵐ w∂annulusMeasure,unsmoothedNormalizedMetric μ h f γ r w=
       r^2*Real.exp (2*v (r • w))/(scaleFactor μ h γ r)^2:=by
  filter_upwards [hv] with w hw
  unfold unsmoothedNormalizedMetric originalNormalizedMetric
  rw [hw,show 2*(conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w))=
      2*conformalLogFactor μ h γ ((r:ℂ)*w)+(-2*f ((r:ℂ)*w)) by ring,Real.exp_add]
  ring

theorem originalChartNormalBounds (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ) (γ r B:ℝ) (hr:0<r)
    (N:Fin 3→ℂ→ℝ)
    (hN:∀ᵐ w∂annulusMeasure,∀ i,DifferentiableAt ℝ (N i) (r • w))
    (hUnit:∀ᵐ w∂annulusMeasure,‖(WithLp.toLp 2 (fun i=>N i (r • w)):Vector3)‖=1)
    (hv:∀ᵐ w∂annulusMeasure,v (r • w)=conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w))
    (hFrame:∀ᵐ w∂annulusMeasure,∃ U V:Vector3,∃ b11 b12 b21 b22:ℝ,
      ‖U‖=1 ∧ ‖V‖=1 ∧ ⟪U,V⟫_ℝ=0 ∧
      actualClassicalGradientVector N 1 (r • w)=Real.exp (v (r • w)) • (b11 • U+b12 • V) ∧
      actualClassicalGradientVector N Complex.I (r • w)=Real.exp (v (r • w)) • (b21 • U+b22 • V) ∧
      b11^2+b12^2+b21^2+b22^2≤B^2):
    ∀ i, (∀ᵐ w∂annulusMeasure,|N i (r • w)|≤1) ∧
      (∀ᵐ w∂annulusMeasure,(complexPartial (fun z=>N i (r • z)) 1 w)^2+
      (complexPartial (fun z=>N i (r • z)) Complex.I w)^2≤
        B^2*(scaleFactor μ h γ r)^2*unsmoothedNormalizedMetric μ h f γ r w):=by
  intro i
  refine ⟨hUnit.mono (fun w hw=>actualUnitNormalComponentBound _ hw i),?_⟩
  filter_upwards [hN,hFrame,chartMetricFromLog μ h f v γ r hv] with w hn hf' ha
  obtain ⟨U,V,b11,b12,b21,b22,hU,hV,hUV,hx,hy,hB⟩:=hf'
  have hs:0<scaleFactor μ h γ r:=by unfold scaleFactor;positivity
  exact rescaledNormalDerivativeBound N r _ hr hs w hn _ _ B ha
    (gaussWeingartenCoordinateBound N (r • w) U V hU hV hUV _ _ _ _ _ B hx hy hB) i

theorem originalChartSmallResidualAlongSequence (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (B:ℝ)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (hscale:Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop)
    (ω:ℕ→ℝ) (hω:Tendsto ω atTop (𝓝 0)) (hω0:∀ k,0≤ω k)
    (F:ℕ→Fin 3→ℂ→ℝ) (N:ℕ→Fin 3→ℂ→ℝ)
    (hn:∀ k i,Measurable (N k i))
    (hnx:∀ k i,Measurable (complexPartial (N k i) 1))
    (hny:∀ k i,Measurable (complexPartial (N k i) Complex.I))
    (hn1:∀ k i,∀ᵐ w∂annulusMeasure,|N k i w|≤1)
    (hnD:∀ k i,∀ᵐ w∂annulusMeasure,(complexPartial (N k i) 1 w)^2+(complexPartial (N k i) Complex.I w)^2≤
      B^2*(scaleFactor μ h γ (rad k).val)^2*unsmoothedNormalizedMetric μ h f γ (rad k).val w)
    (hdual:∀ k i T,|actualClassicalSignedPairing (F k i) T|≤ω k/(scaleFactor μ h γ (rad k).val)*
      Real.sqrt (weightedNormalTestMass (unsmoothedNormalizedMetric μ h f γ (rad k).val) (N k i) (onComplex T.φ) (scaleFactor μ h γ (rad k).val)+
      weightedNormalTestGradient (N k i) (complexPartial (N k i) 1) (complexPartial (N k i) Complex.I) (onComplex T.φ) (onComplex T.dx) (onComplex T.dy))):
    ∀ i ε,0<ε→∀ᶠ k in atTop,∀ T:AnnularSmoothTest,|actualClassicalSignedPairing (F k i) T|≤ε*Real.sqrt T.energy:=by
  intro i ε hε
  let C:=Real.sqrt (normalEnergyConstant B)
  have hC:0<C:=Real.sqrt_pos.2 (by unfold normalEnergyConstant; positivity)
  have he:=hω.eventually_lt_const (show 0<ε/(2*C) by positivity)
  filter_upwards [hrad.eventually (actualNormalWeightedH1Energy μ h0 R hμ h f hm hc fm fc hf0 γ hγ B),
    Filter.tendsto_atTop.mp (hscale.comp hrad) 1,he] with k hk hs hw
  intro T
  let s:=scaleFactor μ h γ (rad k).val
  change 1≤s at hs
  have hs0:0<s:=lt_of_lt_of_le zero_lt_one hs
  have hE:=hk T (N k i) (complexPartial (N k i) 1) (complexPartial (N k i) Complex.I)
    (hn k i) (hnx k i) (hny k i) (hn1 k i) (hnD k i)
  have hsrt:Real.sqrt (normalEnergyConstant B*(1+s)^2*T.energy)=C*(1+s)*Real.sqrt T.energy:=by
    rw [Real.sqrt_mul (mul_nonneg (by unfold normalEnergyConstant; positivity) (sq_nonneg _)),
      Real.sqrt_mul (by unfold normalEnergyConstant; positivity),Real.sqrt_sq (by linarith)]
  have hcoef:ω k/s*(C*(1+s))≤ε:=by
    have hs2:(1+s)/s≤2:=(div_le_iff₀ hs0).2 (by linarith)
    have hw2:ω k*(2*C)<ε:=(lt_div_iff₀ (by positivity)).mp hw
    calc
      _=ω k*C*((1+s)/s):=by ring
      _≤ω k*C*2:=mul_le_mul_of_nonneg_left hs2 (mul_nonneg (hω0 k) hC.le)
      _≤_:=by linarith
  calc
    _≤ω k/s*Real.sqrt _:=hdual k i T
    _≤ω k/s*Real.sqrt (normalEnergyConstant B*(1+s)^2*T.energy):=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (div_nonneg (hω0 k) hs0.le)
    _= (ω k/s*(C*(1+s)))*Real.sqrt T.energy:=by rw [hsrt]; ring
    _≤_:=mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

#print axioms chartMetricFromLog
#print axioms originalChartNormalBounds
#print axioms originalChartSmallResidualAlongSequence
end
end LuRowlettLogPotential
