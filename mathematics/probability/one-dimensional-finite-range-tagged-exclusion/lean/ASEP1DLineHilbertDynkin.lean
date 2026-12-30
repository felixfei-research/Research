import ASEP1DLineObservationDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def lineObservedMP (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    MeasurePreserving (fun a=>lineObserved m S a t) (pathLaw S ρ hρ hρ1 p hp) (palmMeasure ρ hρ hρ1):=
  ⟨(lineObserved_adapted m S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl,lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos t⟩
def lineObservedPullback (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    LineL2 ρ hρ hρ1→ₗᵢ[ℝ]LinePathL2 S ρ hρ hρ1 p hp:=
  Lp.compMeasurePreservingₗᵢ ℝ _ (lineObservedMP m S hS ρ hρ hρ1 p hp hpos t)
def linePairOperator (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    LineL2 ρ hρ hρ1→L[ℝ]LineL2 ρ hρ hρ1:=
  pullbackPairOperator (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0) (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t)
theorem linePairOperator_contract (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal) (f:LineL2 ρ hρ hρ1):
    ‖linePairOperator m S hS ρ hρ hρ1 p hp hpos t f‖≤‖f‖:=pullbackPairOperator_contraction _ _ _
theorem linePairOperator_pairCylinder (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (t:NNReal) (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace):
    inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))=
      ∫a,h (lineObserved m S a 0)*F.1 (lineObserved m S a t) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let H:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  let f:=lineCylinderToLp ρ hρ hρ1 F
  change inner ℝ h (pullbackPairOperator H P f)=_
  rw [pullbackPairOperator_pair,L2.inner_def]
  have h1:((H h):_→ℝ)=ᵐ[μ](fun a=>h (lineObserved m S a 0)):=Lp.coeFn_compMeasurePreserving h (lineObservedMP m S hS ρ hρ hρ1 p hp hpos 0)
  have h2:((P f):_→ℝ)=ᵐ[μ](fun a=>f (lineObserved m S a t)):=Lp.coeFn_compMeasurePreserving f (lineObservedMP m S hS ρ hρ hρ1 p hp hpos t)
  have h3:(fun a=>f (lineObserved m S a t))=ᵐ[μ](fun a=>F.1 (lineObserved m S a t)):=
    (MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)).comp_tendsto (lineObservedMP m S hS ρ hρ hρ1 p hp hpos t).quasiMeasurePreserving.tendsto_ae
  apply integral_congr_ae
  filter_upwards [h1,h2,h3] with a ha hb hc
  rw [ha,hb,hc]
  simp [mul_comm]
theorem lineCylinder_inner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace):
    inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)=∫η,h η*F.1 η ∂palmMeasure ρ hρ hρ1:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η hη
  change inner ℝ (h η) ((MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)) η)=_
  rw [hη];simp [mul_comm]
theorem linePairOperator_Dynkin (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace) (t:NNReal):
    inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))-inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)=
      ∫v in 0..(t:ℝ),inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos v.toNNReal
        (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun a=>h (lineObserved m S a 0)
  have hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) g:=
    (Lp.stronglyMeasurable h).comp_measurable (lineObserved_adapted m S 0)
  have hLp:MemLp g 2 μ:=by
    apply (Lp.memLp h).comp_measurePreserving (lineObservedMP m S hS ρ hρ hρ1 p hp hpos 0)
  have hgI:Integrable g μ:=hLp.integrable (by norm_num)
  have H:=lineObserved_weightedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ F t g hg hgI
  have h0:(∫a,g a*F.1 (lineObserved m S a 0) ∂μ)=∫η,h η*F.1 η ∂palmMeasure ρ hρ hρ1:=by
    have hM:Measurable (fun η=>h η*F.1 η):=(Lp.stronglyMeasurable h).measurable.mul F.2.1
    unfold g
    rw [←integral_map (lineObservedMP m S hS ρ hρ hρ1 p hp hpos 0).measurable.aemeasurable hM.aestronglyMeasurable,
      lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos 0]
  rw [linePairOperator_pairCylinder,lineCylinder_inner,←h0]
  simp_rw [linePairOperator_pairCylinder]
  exact H
#print axioms lineObservedMP
#print axioms linePairOperator_contract
#print axioms linePairOperator_pairCylinder
#print axioms lineCylinder_inner
#print axioms linePairOperator_Dynkin
end
end ASEP1D
