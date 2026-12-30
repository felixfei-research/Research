import ASEPGenericJ1PathAmplitudeScaling
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepFiniteRangePhysicalHorizonCadlagPath (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(H:NNReal)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D):ASEPJ1CadlagPath:=
  asepJ1CadlagScale (Real.sqrt (H:ℝ)) (asepFiniteRangePhysicalCadlagPath D ρ p (r*Real.sqrt (H:ℝ)) z)
theorem asepFiniteRangePhysicalHorizonCadlagEval (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(H:NNReal)(hH:0<H)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D)(k:Fin 2)(t:ASEPBrownianInterval):
    (asepFiniteRangePhysicalHorizonCadlagPath D ρ p H r z).val.eval k t=
      r⁻¹*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k ((r^2).toNNReal*H*t.val.toNNReal) z:=by
  have hH':0<(H:ℝ):=by exact_mod_cast hH
  have hS:0<Real.sqrt (H:ℝ):=Real.sqrt_pos.mpr hH'
  have hs:((r*Real.sqrt (H:ℝ))^2).toNNReal=(r^2).toNNReal*H:=by
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity),mul_pow,Real.sq_sqrt H.coe_nonneg]
  change Real.sqrt (H:ℝ)*((r*Real.sqrt (H:ℝ))⁻¹*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k
    (((r*Real.sqrt (H:ℝ))^2).toNNReal*t.val.toNNReal) z)=_
  rw [hs,←mul_assoc]
  have he:Real.sqrt (H:ℝ)*(r*Real.sqrt (H:ℝ))⁻¹=r⁻¹:=by
    by_cases hr:r=0
    · simp [hr]
    · field_simp
  rw [he]
def asepFiniteRangePhysicalHorizonCadlagLaw (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(H:NNReal)(r:ℝ):ProbabilityMeasure ASEPJ1CadlagPath:=
  (asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 p hp (r*Real.sqrt (H:ℝ))).map (asepJ1CadlagScaleLipschitz (Real.sqrt (H:ℝ))).continuous.measurable.aemeasurable
def asepBrownianHorizonCadlagLaw (A B C:ℝ)(H:NNReal):ProbabilityMeasure ASEPJ1CadlagPath:=
  (asepBrownianCadlagLaw A B C).map (asepJ1CadlagScaleLipschitz (Real.sqrt (H:ℝ))).continuous.measurable.aemeasurable
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalAllHorizonFCLTCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate
    ∃u v:ASEPFiniteRangeArrowL2 D,∃A B C:ℝ,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      0<A∧0<C∧(∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•Z‖^2)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 0 T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 1 T a)^2 ∂μ)) atTop (𝓝 (‖Z‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,F 0 T a*F 1 T a ∂μ)) atTop (𝓝 (inner ℂ U Z).re))∧
      (∀H:NNReal,0<H→Tendsto (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 q.rate q.nonneg H) atTop (𝓝 (asepBrownianHorizonCadlagLaw A B C H))):=by
  intro D q μ F
  obtain ⟨u,v,A,B,C,hA,hC,hGram,hCov,H⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLTCovariance ρ hρ hρ1 S hS p hp hpos hv hgen
  refine ⟨u,v,A,B,C,hA,hC,hGram,hCov,?_⟩
  intro T hT
  have hc:0<Real.sqrt (T:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hT)
  have ht:Tendsto (fun r:ℝ=>r*Real.sqrt (T:ℝ)) atTop atTop:=by
    simp_rw [mul_comm _ (Real.sqrt (T:ℝ))]
    exact (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
  exact (ProbabilityMeasure.continuous_map (asepJ1CadlagScaleLipschitz (Real.sqrt (T:ℝ))).continuous).continuousAt.tendsto.comp (H.comp ht)
#print axioms asepFiniteRangePhysicalHorizonCadlagEval
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalAllHorizonFCLTCovariance
end
end ASEPTwoPin
