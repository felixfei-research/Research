import ASEP1DIntegralSquareMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def lineCylinderIntegral (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (T:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=∫v in 0..(T:ℝ),F.1 (lineObserved m S ω v.toNNReal)
theorem lineCylinderIntegral_memLp (m:Bool) (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace) (T:NNReal):
    MemLp (lineCylinderIntegral m S F T) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨B,hB⟩:=F.2.2.1
  have hM:Measurable (lineCylinderIntegral m S F T):=jointlyMeasurable_intervalIntegral (fun ω v=>F.1 (lineObserved m S ω v)) (F.2.1.comp (lineObserved_jointMeasurable m S)) 0 T (zero_le _)
  apply MemLp.of_bound hM.stronglyMeasurable.aestronglyMeasurable (B*(T:ℝ))
  apply Eventually.of_forall;intro ω
  unfold lineCylinderIntegral
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=B) (f:=fun v=>F.1 (lineObserved m S ω v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact hB _)
  simpa [abs_of_nonneg (NNReal.coe_nonneg T)] using H
def lineCylinderIntegralL2 (m:Bool) (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace) (T:NNReal):LinePathL2 S ρ hρ hρ1 p hp:=
  (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp F T).toLp _
theorem lineCylinderIntegralL2_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (T:NNReal):
    ‖lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T‖≤(T:ℝ)*‖lineCylinderToLp ρ hρ hρ1 F‖:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  obtain ⟨C,hC⟩:=F.2.2.1
  have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
  let g:=fun (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>F.1 (lineObserved m S ω v.toNNReal)
  have hg:Measurable (Function.uncurry g):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>F.1 (lineObserved m S q.1 q.2)):=F.2.1.comp (lineObserved_jointMeasurable m S)
    change Measurable ((fun q:PathTime S=>F.1 (lineObserved m S q.1 q.2)) ∘ (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)))
    exact hg0.comp Hm
  have hG:Integrable (fun q=>(g q.1 q.2)^2) (μ.prod ν):=Integrable.of_bound (hg.pow_const 2).stronglyMeasurable.aestronglyMeasurable (C^2) (Eventually.of_forall fun q=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (g q.1 q.2)]
    exact (sq_le_sq₀ (abs_nonneg _) hC0).mpr (hC _))
  have hM:∀ω,MemLp (g ω) 2 ν:=fun ω=>MemLp.of_bound (hg.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hC _)
  have hν:ν.real Set.univ=(T:ℝ):=by unfold ν Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by simp),sub_zero]
  have hP:∀ω,(lineCylinderIntegral m S F T ω)^2≤(T:ℝ)*(∫v,(g ω v)^2∂ν):=by
    intro ω
    unfold lineCylinderIntegral
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    have H:=integral_square_mass_bound ν (g ω) (hM ω)
    rw [hν] at H
    exact H
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold lineCylinderIntegralL2
  rw [actualPalmRealLpSquareIntegral,mul_pow]
  have hI:Integrable (fun ω=>(lineCylinderIntegral m S F T ω)^2) μ:=by
    have H:=lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp F T
    simpa only [pow_two] using H.integrable_mul H
  have hJ:Integrable (fun ω=>∫v,(g ω v)^2∂ν) μ:=hG.integral_prod_left
  apply (integral_mono hI (hJ.const_mul (T:ℝ)) hP).trans
  rw [integral_const_mul,integral_integral_swap hG]
  have E(v:ℝ):(∫ω,(g ω v)^2∂μ)=∫η,F.1 η^2∂palmMeasure ρ hρ hρ1:=by
    unfold g
    rw [←integral_map (lineObservedMP m S hS ρ hρ hρ1 p hp hpos v.toNNReal).measurable.aemeasurable (F.2.1.pow_const 2).aestronglyMeasurable,lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos]
  simp_rw [E]
  rw [integral_const,smul_eq_mul,hν]
  change (T:ℝ)*((T:ℝ)*(∫η,F.1 η^2∂palmMeasure ρ hρ hρ1))≤_
  unfold lineCylinderToLp
  change (T:ℝ)*((T:ℝ)*(∫η,F.1 η^2∂palmMeasure ρ hρ hρ1))≤(T:ℝ)^2*‖(lineCylinder_memLp ρ hρ hρ1 F).toLp F.1‖^2
  rw [actualPalmRealLpSquareIntegral]
  ring_nf
  exact le_rfl
#print axioms lineCylinderIntegral_memLp
#print axioms lineCylinderIntegralL2_bound
end
end ASEP1D
