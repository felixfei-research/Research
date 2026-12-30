import ASEP1DLineJumpGraphCompletion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def lineDynkinIncrement (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  F.1 (lineObserved m S ω (s+d))-F.1 (lineObserved m S ω s)-
    ∫v in (s:ℝ)..((s+d:NNReal):ℝ),(lineGeneratorLinear m S hS p hp L hL hZ F).1 (lineObserved m S ω v.toNNReal)
theorem lineDynkinIncrement_measurable (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal):
    Measurable (lineDynkinIncrement m S hS p hp L hL hZ F s d):=by
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  have hF(t:NNReal):Measurable (fun ω=>F.1 (lineObserved m S ω t)):=F.2.1.comp ((lineObserved_adapted m S t).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  have hI:=jointlyMeasurable_intervalIntegral (fun ω v=>G.1 (lineObserved m S ω v)) (G.2.1.comp (lineObserved_jointMeasurable m S)) s (s+d) (by simp)
  exact ((hF (s+d)).sub (hF s)).sub hI
theorem lineDynkinIncrement_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (C D:ℝ) (hC:∀η,|F.1 η|≤C) (hD:∀η,|(lineGeneratorLinear m S hS p hp L hL hZ F).1 η|≤D)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    |lineDynkinIncrement m S hS p hp L hL hZ F s d ω|≤2*C+D*(d:ℝ):=by
  unfold lineDynkinIncrement
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=> (lineGeneratorLinear m S hS p hp L hL hZ F).1 (lineObserved m S ω v.toNNReal))
    (a:=(s:ℝ)) (b:=((s+d:NNReal):ℝ)) (C:=D) (fun v hv=>by rw [Real.norm_eq_abs];exact hD _)
  rw [Real.norm_eq_abs,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)] at H
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [hC (lineObserved m S ω (s+d)),hC (lineObserved m S ω s)])) H)
theorem lineDynkinIncrement_memLp (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal):
    MemLp (lineDynkinIncrement m S hS p hp L hL hZ F s d) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨C,hC⟩:=F.2.2.1
  obtain ⟨D,hD⟩:=(lineGeneratorLinear m S hS p hp L hL hZ F).2.2.1
  exact MemLp.of_bound (lineDynkinIncrement_measurable m S hS p hp L hL hZ F s d).stronglyMeasurable.aestronglyMeasurable (2*C+D*d)
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact lineDynkinIncrement_bound m S hS p hp L hL hZ F s d C D hC hD ω)
theorem shiftedTime_integral {α:Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (g:NNReal→α) (s d:NNReal):
    (∫v in 0..(d:ℝ),g (s+v.toNNReal))=∫v in (s:ℝ)..((s+d:NNReal):ℝ),g v.toNNReal:=by
  calc
    _=∫v in 0..(d:ℝ),g (v+(s:ℝ)).toNNReal:=by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by positivity:0≤(d:ℝ))] at hv
      have H:s+v.toNNReal=(v+(s:ℝ)).toNNReal:=by
        apply NNReal.eq
        rw [NNReal.coe_add,Real.coe_toNNReal _ hv.1,Real.coe_toNNReal _ (add_nonneg hv.1 (NNReal.coe_nonneg s))]
        ring
      exact congrArg g H
    _=_:=by
      simpa only [zero_add,NNReal.coe_add,add_comm (d:ℝ) (s:ℝ)] using intervalIntegral.integral_comp_add_right (a:=0) (b:=(d:ℝ)) (fun v:ℝ=>g v.toNNReal) (s:ℝ)
theorem lineDynkinIncrement_setZero (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    ∫ω in B,lineDynkinIncrement m S hS p hp L hL hZ F s d ω∂pathLaw S ρ hρ hρ1 p hp=0:=by
  let R:=physicalCylinderRadius F
  have hRF:=physicalCylinderRadius_spec F
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  cases m
  · exact ambientCylinder_adapted_Dynkin S hS ρ hρ hρ1 p hp hpos R L hRF.1 hL hZ F.1 hRF.2 hM C hC s (s+d) (by simp) B hB
  · have H:=actualMarkedCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hRF.1 hL hZ F.1 hRF.2 s d B hB
    unfold lineDynkinIncrement
    have e:∀ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S),
      (∫v in 0..(d:ℝ),markedEnvGenerator S p R L F.1 (envAt S ω (s+v.toNNReal)))=
      ∫v in (s:ℝ)..((s+d:NNReal):ℝ),markedEnvGenerator S p R L F.1 (envAt S ω v.toNNReal):=
      fun ω=>shiftedTime_integral (fun t=>markedEnvGenerator S p R L F.1 (envAt S ω t)) s d
    simp_rw [e] at H
    exact H
#print axioms lineDynkinIncrement_measurable
#print axioms lineDynkinIncrement_bound
#print axioms lineDynkinIncrement_memLp
#print axioms lineDynkinIncrement_setZero
end
end ASEP1D
