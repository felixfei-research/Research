import ASEP1DReadyMeasureWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem ambient_setIntegral_stationary (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (g:(ℤ→Bool)→ℝ) (hg:Measurable g):
    (∫ω in (actualAmbientOrderEnvAdapted S t)⁻¹'E,g (actualAmbientOrderEnvAdapted S t ω) ∂pathLaw S ρ hρ hρ1 p hp)=∫ξ in E,g ξ ∂palmMeasure ρ hρ hρ1:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=actualAmbientOrderEnvAdapted S t
  have hf:Measurable f:=(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  have H:Measure.map f (μ.restrict (f⁻¹'E))=(palmMeasure ρ hρ hρ1).restrict E:=by
    ext C hC
    rw [Measure.map_apply hf hC,Measure.restrict_apply (hf hC),←Set.preimage_inter,Measure.restrict_apply hC,←Measure.map_apply hf (hC.inter hE),actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos t]
  rw [←H,integral_map hf.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable]
theorem ambient_readyEnergy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (Q:ℕ) (d:LineL2 ρ hρ hρ1) (A B C:ℝ)
    (hA: (∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1)≤A)
    (hBC:∀t:NNReal,(lineEndpointNorm false S hS ρ hρ hρ1 p hp hpos d t)^2≤ B*(t:ℝ)+C*(t:ℝ)^2)
    (t:NNReal):
    (∫ω in (actualAmbientOrderEnvAdapted S t)⁻¹'(anchorReadySet Q),(d (actualAmbientOrderEnvAdapted S 0 ω))^2 ∂pathLaw S ρ hρ hρ1 p hp)
      ≤2*A+2*(B*(t:ℝ)+C*(t:ℝ)^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=fun t ω=>d (actualAmbientOrderEnvAdapted S t ω)
  let E:=(actualAmbientOrderEnvAdapted S t)⁻¹'(anchorReadySet Q)
  have hMeas:Measurable (fun η=>(d η)^2):=(Lp.stronglyMeasurable d).measurable.pow_const _
  have hLp(v:NNReal):MemLp (f v) 2 μ:=(Lp.memLp d).comp_measurePreserving (lineObservedMP false S hS ρ hρ hρ1 p hp hpos v)
  have hI(v:NNReal):Integrable (fun ω=>(f v ω)^2) μ:=(memLp_two_iff_integrable_sq (hLp v).aestronglyMeasurable).mp (hLp v)
  have hD:Integrable (fun ω=>(f t ω-f 0 ω)^2) μ:=(memLp_two_iff_integrable_sq ((hLp t).sub (hLp 0)).aestronglyMeasurable).mp ((hLp t).sub (hLp 0))
  have hEq:(∫ω in E,(f t ω)^2 ∂μ)=∫η in anchorReadySet Q,(d η)^2 ∂palmMeasure ρ hρ hρ1:=ambient_setIntegral_stationary S hS ρ hρ hρ1 p hp hpos t (anchorReadySet Q) (anchorReadySet_measurable Q) _ hMeas
  have hAE:∀ᵐη∂palmMeasure ρ hρ hρ1,labTwoSided η:=(ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1)
  have hEq':(∫η in anchorReadySet Q,(d η)^2 ∂palmMeasure ρ hρ hρ1)=∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_indicator (anchorReadySet_measurable Q),←integral_indicator (anchorVacancySet_measurable (Q:ℤ))]
    apply integral_congr_ae
    filter_upwards [hAE] with η hη
    simp only [Set.indicator_apply,anchorReadySet_exact Q η hη]
  have hDI:(∫ω,(f t ω-f 0 ω)^2 ∂μ)≤B*(t:ℝ)+C*(t:ℝ)^2:=by
    have H:=hBC t
    rw [lineEndpointNorm_sq_integral false S hS ρ hρ hρ1 p hp hpos d t] at H
    exact H
  have hDI':(∫ω in E,(f t ω-f 0 ω)^2 ∂μ)≤B*(t:ℝ)+C*(t:ℝ)^2:=(integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun ω=>sq_nonneg _) hD).trans hDI
  calc
    _≤∫ω in E,2*(f t ω)^2+2*(f t ω-f 0 ω)^2 ∂μ:=by
      apply integral_mono (hI 0).integrableOn (((hI t).const_mul 2).add (hD.const_mul 2)).integrableOn
      intro ω
      change (f 0 ω)^2≤2*(f t ω)^2+2*(f t ω-f 0 ω)^2
      nlinarith [sq_nonneg (2*f t ω-f 0 ω)]
    _=2*(∫ω in E,(f t ω)^2 ∂μ)+2*(∫ω in E,(f t ω-f 0 ω)^2∂μ):=by rw [integral_add ((hI t).const_mul 2).integrableOn (hD.const_mul 2).integrableOn,integral_const_mul,integral_const_mul]
    _≤_:=by rw [hEq,hEq'];linarith
#print axioms ambient_setIntegral_stationary
#print axioms ambient_readyEnergy
end
end ASEP1D
