import ASEPActualBulkIntegratedCutoff
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualBulkParentGradientSeq (n:ℕ) (hn:0<n) (v:Site) (B:ActualBulkChildPair n v)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2):JointOrbitSeq:=
  jointMarkedGradientSeq n hn (B.val.erase v) (by rw [Finset.card_erase_of_mem B.property.2.2,B.property.1,Nat.add_sub_cancel]) (0,0) v f hf

def actualBulkChildLineSeq (n:ℕ) (v:Site) (B:ActualBulkChildPair n v)
    (g:Finset Site→ℂ) (hg:Summable fun X=>‖g X‖^2):JointOrbitSeq:=
  jointLineSeq (n+1) (by omega) B.val B.property.1 g hg

theorem actualBulkParentGradientSeq_val (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0)) (B:ActualBulkChildPair n v)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (p:Fin 2→ℤ):
    actualBulkParentGradientSeq n hn v B f hf p=f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0))):=by
  unfold actualBulkParentGradientSeq
  rw [jointMarkedGradient_val,←jointShiftCloud_swap,actualBulkParentSwap n v hv B]

theorem actualBulkOrbitPairing (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0)) (B:ActualBulkChildPair n v)
    (f g:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (hg:Summable fun X=>‖g X‖^2):
    (∑'p:Fin 2→ℤ,star (g (jointShiftCloud p B.val))*(f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0)))))=
      ∫z:UnitTorus2,star (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z B.val)*
        (actualReferenceFiberOfSpectrum n hn f hf z (B.val.erase v)-actualReferenceFiberOfSpectrum n hn f hf z (B.val.erase (0,0))):=by
  let U:=actualBulkParentGradientSeq n hn v B f hf
  let V:=actualBulkChildLineSeq n v B g hg
  have h:=LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm V U
  change inner ℂ (jointMomentumSpectrum V) (jointMomentumSpectrum U)=inner ℂ V U at h
  rw [L2.inner_def,lp.inner_eq_tsum] at h
  simp only [RCLike.inner_apply] at h
  -- Complex inner product is conjugate-linear in the first argument.
  have hreal:∀p:Fin 2→ℤ,V p=g (jointShiftCloud p B.val):=jointLineSeq_val (n+1) (by omega) B.val B.property.1 g hg
  have hpar:∀p:Fin 2→ℤ,U p=f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0))):=
    actualBulkParentGradientSeq_val n hn v hv B f hf
  have hsum:(∑'p:Fin 2→ℤ,star (V p)*U p)=(∑'p:Fin 2→ℤ,star (g (jointShiftCloud p B.val))*(f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0))))):=by
    apply tsum_congr;intro p;rw [hreal,hpar]
  have hinner:(∑'p:Fin 2→ℤ,star (V p)*U p)=∫ z:UnitTorus2,star (jointMomentumSpectrum V z)*jointMomentumSpectrum U z:=by
    convert h.symm using 1
    · apply tsum_congr;intro i;exact mul_comm _ _
    · apply integral_congr_ae;filter_upwards with z;exact mul_comm _ _
  rw [←hsum,hinner]
  apply integral_congr_ae
  filter_upwards [actualReferenceSpectrum_line (n+1) (by omega) g hg B.val B.property.1,
    actualReferenceSpectrum_marked n hn f hf (B.val.erase v) (by rw [Finset.card_erase_of_mem B.property.2.2,B.property.1,Nat.add_sub_cancel]) (0,0) v] with z hzC hzP
  change jointMomentumSpectrum V z=actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z B.val at hzC
  change jointMomentumSpectrum U z=actualReferenceFiberOfSpectrum n hn f hf z (B.val.erase v)-actualReferenceFiberOfSpectrum n hn f hf z (swapSet (0,0) v (B.val.erase v)) at hzP
  rw [hzC,hzP,actualBulkParentSwap n v hv B]

#print axioms actualBulkOrbitPairing
end
end ASEPTwoPin
