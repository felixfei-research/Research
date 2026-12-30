import ASEP1DGapCylinderClosedGraph
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineBoundedToLp_congr (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f g:(ℤ→Bool)→ℝ) (hf:Measurable f) (hg:Measurable g)
    (C D:ℝ) (hC:∀η,|f η|≤C) (hD:∀η,|g η|≤D) (h:f=ᵐ[palmMeasure ρ hρ hρ1]g):
    lineBoundedToLp ρ hρ hρ1 f hf C hC=lineBoundedToLp ρ hρ hρ1 g hg D hD:=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (lineBounded_memLp ρ hρ hρ1 f hf C hC)).trans (h.trans (MemLp.coeFn_toLp (lineBounded_memLp ρ hρ hρ1 g hg D hD)).symm)
theorem orderRerootHilbert_bounded (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ) (f:(ℤ→Bool)→ℝ) (hf:Measurable f)
    (C:ℝ) (hC:∀η,|f η|≤C):
    orderRerootHilbert ρ hρ hρ1 k (lineBoundedToLp ρ hρ hρ1 f hf C hC)=
      lineBoundedToLp ρ hρ hρ1 (fun η=>f (orderReroot η k)) (hf.comp (orderRerootMP ρ hρ hρ1 k).measurable) C (fun η=>hC _):=by
  let P:=orderRerootMP ρ hρ hρ1 k
  let F:=lineBoundedToLp ρ hρ hρ1 f hf C hC
  have H:=Lp.coeFn_compMeasurePreserving F P
  have H2:((F):_→ℝ)=ᵐ[palmMeasure ρ hρ hρ1]f:=MemLp.coeFn_toLp (lineBounded_memLp ρ hρ hρ1 f hf C hC)
  apply Lp.ext
  exact H.trans ((H2.comp_tendsto P.quasiMeasurePreserving.tendsto_ae).trans (MemLp.coeFn_toLp (lineBounded_memLp ρ hρ hρ1 (fun η=>f (orderReroot η k)) (hf.comp P.measurable) C (fun η=>hC _))).symm)
theorem orderGraph_cylinderShift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (F:LineCylinderSpace):
    (orderRerootHilbert ρ hρ hρ1 k (lineCylinderToLp ρ hρ hρ1 F),
      orderRerootHilbert ρ hρ hρ1 k (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS p hp L hL hZ F)))∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=by
  let R:=physicalCylinderRadius F
  let V:=Finset.Icc (-R) R
  let G:=F.1∘gapDecode
  let U:=lineGeneratorLinear false S hS p hp L hL hZ F
  let P:=orderRerootMP ρ hρ hρ1 k
  let T:=orderRerootHilbert ρ hρ hρ1 k
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hU,⟨D,hD⟩,_⟩:=U.2
  have hG:gapCylinderSupport V G:=physicalCylinder_as_gapCylinder R F.1 (physicalCylinderRadius_spec F).2
  have hM':Measurable (G∘gapShift k):=hM.comp (gapDecode_measurable.comp (measurable_pi_lambda _ fun j=>measurable_pi_apply _))
  have hGG:gapCylinderSupport (gapShiftSupport k V) (G∘gapShift k):=gapCylinder_shiftSupport k V G hG
  have H:=gapCylinder_closedGraph ρ hρ hρ1 S hS p hp L hL hZ (gapShiftSupport k V) (G∘gapShift k) hGG hM' C (fun g=>hC _)
  change (T (lineBoundedToLp ρ hρ hρ1 F.1 hM C hC),T (lineBoundedToLp ρ hρ hρ1 U.1 hU D hD))∈_
  rw [orderRerootHilbert_bounded,orderRerootHilbert_bounded]
  have hE1:(fun η=>F.1 (orderReroot η k))=ᵐ[palmMeasure ρ hρ hρ1]((G∘gapShift k)∘gapSequence):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    have he:gapShift k (gapSequence η)=gapSequence (orderReroot η k):=funext fun j=>(gapSequence_reroot η k j hr hl).symm
    simp only [Function.comp_apply,G,he,gapDecode_encode _ (orderReroot_unboundedRight η k hr hl) (orderReroot_unboundedLeft η k hr hl)]
  have hE2:(fun η=>U.1 (orderReroot η k))=ᵐ[palmMeasure ρ hρ hρ1](orderGapGenerator S p L (gapShiftSupport k V) (G∘gapShift k)):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    rw [orderGapGenerator_shift S p L k V G η ⟨hr,hl⟩,physicalGapGenerator_eq S p L R (physicalCylinderRadius_spec F).1 hZ F.1 (physicalCylinderRadius_spec F).2 _ ⟨orderReroot_unboundedRight η k hr hl,orderReroot_unboundedLeft η k hr hl⟩]
    rfl
  have e1:=lineBoundedToLp_congr ρ hρ hρ1 (fun η=>F.1 (orderReroot η k)) _ (hM.comp P.measurable) (hM'.comp gapSequence_measurable) C C (fun η=>hC _) (fun η=>hC _) hE1
  have e2:=lineBoundedToLp_congr ρ hρ hρ1 (fun η=>U.1 (orderReroot η k)) _ (hU.comp P.measurable) (orderGapGenerator_measurable S p L _ _ hM') D _ (fun η=>hD _) (orderGapGenerator_bound S p hp L _ _ C (fun g=>hC _)) hE2
  rw [e1,e2]
  exact H
#print axioms lineBoundedToLp_congr
#print axioms orderRerootHilbert_bounded
#print axioms orderGraph_cylinderShift
end
end ASEP1D
