import ASEP1DGapDecodeEncodeInverse
import ASEP1DGapGeneratorMeasurable
import ASEP1DGapGeneratorShift
import ASEP1DActualGapCylinderDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def pureGapGenerator (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (g:ℤ→ℕ):ℝ:=
  orderGapGenerator S p L V F (gapDecode g)
theorem pureGapGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:Measurable F):
    Measurable (pureGapGenerator S p L V F):=(orderGapGenerator_measurable S p L V F hF).comp gapDecode_measurable
theorem pureGapGenerator_encode (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (η:ℤ→Bool) (hη:labTwoSided η):
    pureGapGenerator S p L V F (gapSequence η)=orderGapGenerator S p L V F η:=by
  unfold pureGapGenerator
  rw [gapDecode_encode η hη.1 hη.2]
theorem pureGapGenerator_shift (S:Finset ℤ) (p:ℤ→ℝ) (L k:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (g:ℤ→ℕ):
    pureGapGenerator S p L (gapShiftSupport k V) (F ∘ gapShift k) g=pureGapGenerator S p L V F (gapShift k g):=by
  unfold pureGapGenerator
  rw [orderGapGenerator_shift S p L k V F (gapDecode g) (gapDecode_twoSided g)]
  have hη:=gapDecode_twoSided g
  have hr:labTwoSided (orderReroot (gapDecode g) k):=⟨orderReroot_unboundedRight _ _ hη.1 hη.2,orderReroot_unboundedLeft _ _ hη.1 hη.2⟩
  have he:gapSequence (orderReroot (gapDecode g) k)=gapShift k g:=by
    ext j
    rw [gapSequence_reroot _ _ _ hη.1 hη.2,gapSequence_decode]
    rfl
  rw [←he,gapDecode_encode _ hr.1 hr.2]
theorem actualPureGapCylinder_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F)
    (hM:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,F (actualAmbientGapAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,F (actualAmbientGapAdapted S s a) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,(∫v in (s:ℝ)..(t:ℝ),pureGapGenerator S p L V F (actualAmbientGapAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp:=by
  rw [actualAmbientGapCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos L hL hZ V F hF hM C hC s t hst B hB]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp] with a ha
  apply intervalIntegral.integral_congr
  intro v hv
  exact (pureGapGenerator_encode S p L V F _ (ha v.toNNReal)).symm
#print axioms pureGapGenerator_measurable
#print axioms pureGapGenerator_encode
#print axioms pureGapGenerator_shift
#print axioms actualPureGapCylinder_Dynkin
end
end ASEP1D
