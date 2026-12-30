import ASEP1DLineWeightedIncrement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineObserved_product_stationary (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F G:LineCylinderSpace) (s:NNReal):
    ∫ω,F.1 (lineObserved m S ω s)*G.1 (lineObserved m S ω s)∂pathLaw S ρ hρ hρ1 p hp=
      inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G):=by
  rw [←integral_map (lineObservedMP m S hS ρ hρ hρ1 p hp hpos s).aemeasurable (F.2.1.mul G.2.1).stronglyMeasurable.aestronglyMeasurable,lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos s,lineCylinder_inner]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η hη
  change (lineCylinderToLp ρ hρ hρ1 F) η=F.1 η at hη
  rw [hη]
theorem lineObserved_crossMoment_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace)
    (C D:ℝ) (hC:∀η,|F.1 η|≤C) (hD:∀η,|(lineGeneratorLinear m S hS p hp L hL hZ G).1 η|≤D) (s d:NNReal):
    |(∫ω,F.1 (lineObserved m S ω s)*G.1 (lineObserved m S ω (s+d))∂pathLaw S ρ hρ hρ1 p hp)-
      inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)|≤C*D*(d:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun ω=>F.1 (lineObserved m S ω s)
  let H:=lineGeneratorLinear m S hS p hp L hL hZ G
  have hfM:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) f:=(F.2.1.comp (lineObserved_adapted m S s)).stronglyMeasurable
  have hfI:Integrable f μ:=Integrable.of_bound (hfM.mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable C (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hC _)
  have E:=lineObserved_shiftedWeightedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ G s d f hfM hfI
  unfold f at E
  rw [lineObserved_product_stationary m S hS ρ hρ hρ1 p hp hpos F G s] at E
  rw [E]
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  have hD0:0≤D:=(abs_nonneg _).trans (hD default)
  have Bnd:∀v:ℝ,‖∫ω,F.1 (lineObserved m S ω s)*H.1 (lineObserved m S ω (s+v.toNNReal)) ∂μ‖≤C*D:=by
    intro v
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ω=>F.1 (lineObserved m S ω s)*H.1 (lineObserved m S ω (s+v.toNNReal))) (C:=C*D) (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0)
    simpa [Measure.real,measure_univ] using H
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(d:ℝ)) (C:=C*D) (fun v hv=>Bnd v)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at B
  exact B
theorem stationarySquareDifference_integral {α:Type*} [MeasurableSpace α] (μ:Measure α) (f g:α→ℝ)
    (hf:Integrable (fun x=>(f x)^2) μ) (hg:Integrable (fun x=>(g x)^2) μ)
    (hfg:Integrable (fun x=>f x*g x) μ) (he:(∫x,(f x)^2∂μ)=∫x,(g x)^2∂μ):
    (∫x,(g x-f x)^2∂μ)= -2*((∫x,f x*g x∂μ)-(∫x,(f x)^2∂μ)):=by
  have H:∀x,(g x-f x)^2=((fun x=>(g x)^2)+(fun x=>(f x)^2)-(fun x=>2*(f x*g x))) x:=by intro x;simp only [Pi.sub_apply,Pi.add_apply];ring
  simp_rw [H]
  change (∫x,((fun x=>(g x)^2)+(fun x=>(f x)^2)) x-2*(f x*g x)∂μ)=_
  rw [integral_sub (hg.add hf) (hfg.const_mul 2)]
  change (∫x,((fun x=>(g x)^2)+(fun x=>(f x)^2)) x∂μ)-(∫x,2*(f x*g x)∂μ)=_
  have A:=integral_add hg hf
  change (∫x,((fun x=>(g x)^2)+(fun x=>(f x)^2)) x∂μ)=_ at A
  rw [A,integral_const_mul,←he]
  ring
theorem lineObserved_endpointEnergyError (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (C D:ℝ) (hC:∀η,|F.1 η|≤C)
    (hD:∀η,|(lineGeneratorLinear m S hS p hp L hL hZ (lineGeneratorLinear m S hS p hp L hL hZ F)).1 η|≤D) (s d:NNReal):
    |(∫ω,(F.1 (lineObserved m S ω (s+d))-F.1 (lineObserved m S ω s))^2∂pathLaw S ρ hρ hρ1 p hp)-
      (-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F)))*(d:ℝ)|≤2*C*D*(d:ℝ)^2:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun t ω=>F.1 (lineObserved m S ω t)
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let g:=fun t ω=>G.1 (lineObserved m S ω t)
  let A:=inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)
  have hfM(t:NNReal):Measurable (f t):=F.2.1.comp ((lineObserved_adapted m S t).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  have hfI(t:NNReal):Integrable (f t) μ:=Integrable.of_bound (hfM t).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hC _)
  have hProd(t v:NNReal):Integrable (fun ω=>f t ω*f v ω) μ:=integrable_boundedRight μ _ _ (hfI t) (hfM v) C (fun ω=>hC _)
  have hSquare(t:NNReal):Integrable (fun ω=>(f t ω)^2) μ:=by simpa only [pow_two] using hProd t t
  have hEq(t:NNReal):(∫ω,(f t ω)^2∂μ)=inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 F):=by simpa only [pow_two] using lineObserved_product_stationary m S hS ρ hρ hρ1 p hp hpos F F t
  have HE:(∫ω,(f (s+d) ω-f s ω)^2∂μ)= -2*((∫ω,f s ω*f (s+d) ω∂μ)-(∫ω,f s ω*f s ω∂μ)):=by
    simpa only [pow_two] using stationarySquareDifference_integral μ (f s) (f (s+d)) (hSquare s) (hSquare (s+d)) (hProd s (s+d)) ((hEq s).trans (hEq (s+d)).symm)
  have H:=lineObserved_shiftedWeightedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d (f s) (F.2.1.comp (lineObserved_adapted m S s)).stronglyMeasurable (hfI s)
  change (∫ω,f s ω*f (s+d) ω∂μ)-(∫ω,f s ω*f s ω∂μ)=_ at H
  rw [H] at HE
  change |(∫ω,(f (s+d) ω-f s ω)^2∂μ)-(-2*A)*(d:ℝ)|≤_
  rw [HE]
  have hMeas:Measurable (fun v:ℝ=>∫ω,f s ω*g (s+v.toNNReal) ω∂μ):=by
    have h1:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g (s+q.2.toNNReal) q.1):=by
      have hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>((q.1,s+q.2.toNNReal):PathTime S)):=measurable_fst.prodMk (measurable_const.add ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd))
      change Measurable (G.1 ∘ (Function.uncurry (lineObserved m S)) ∘ (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>((q.1,s+q.2.toNNReal):PathTime S)))
      exact G.2.1.comp ((lineObserved_jointMeasurable m S).comp hm)
    exact (StronglyMeasurable.integral_prod_left (μ:=μ) (((hfM s).comp measurable_fst).mul h1).stronglyMeasurable).measurable
  obtain ⟨C',hC'⟩:=G.2.2.1
  have hI:IntervalIntegrable (fun v:ℝ=>∫ω,f s ω*g (s+v.toNNReal) ω∂μ) volume 0 d:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    apply Integrable.of_bound hMeas.stronglyMeasurable.aestronglyMeasurable (C*C')
    exact Eventually.of_forall fun v=>by
      have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ω=>f s ω*g (s+v.toNNReal) ω) (C:=C*C') (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hC _) (hC' _) (abs_nonneg _) ((abs_nonneg _).trans (hC default)))
      simpa [Measure.real,measure_univ] using H
  have hBnd:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v:ℝ=>(∫ω,f s ω*g (s+v.toNNReal) ω∂μ)-A) (a:=0) (b:=(d:ℝ)) (C:=C*D*(d:ℝ)) (fun v hv=>by
    rw [Real.norm_eq_abs]
    have hv':v∈Set.Icc 0 (d:ℝ):=by
      rw [Set.uIoc_of_le (by positivity:0≤(d:ℝ))] at hv
      exact ⟨hv.1.le,hv.2⟩
    have H:=lineObserved_crossMoment_bound m S hS ρ hρ hρ1 p hp hpos L hL hZ F G C D hC hD s v.toNNReal
    rw [Real.coe_toNNReal _ hv'.1] at H
    exact H.trans (mul_le_mul_of_nonneg_left hv'.2 (mul_nonneg ((abs_nonneg _).trans (hC default)) ((abs_nonneg _).trans (hD default)))))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub hI intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,abs_of_nonneg (NNReal.coe_nonneg _)] at hBnd
  change |-2*(∫v in 0..(d:ℝ),∫ω,f s ω*g (s+v.toNNReal) ω∂μ)-(-2*A)*(d:ℝ)|≤_
  have e:-2*(∫v in 0..(d:ℝ),∫ω,f s ω*g (s+v.toNNReal) ω∂μ)-(-2*A)*(d:ℝ)= -2*((∫v in 0..(d:ℝ),∫ω,f s ω*g (s+v.toNNReal) ω∂μ)-(d:ℝ)*A):=by ring
  rw [e,abs_mul,abs_of_nonpos (by norm_num: (-2:ℝ)≤0)]
  nlinarith only [hBnd]
#print axioms lineObserved_product_stationary
#print axioms lineObserved_crossMoment_bound
#print axioms lineObserved_endpointEnergyError
end
end ASEP1D
