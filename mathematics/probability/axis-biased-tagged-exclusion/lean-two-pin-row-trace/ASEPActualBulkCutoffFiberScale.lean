import ASEPActualBulkPhysicalDirectIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceBoundedFiberScalar (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    ∀ᵐ z:UnitTorus2 ∂volume,∀ B:Finset Site,actualReferenceFiberOfSpectrum n hn
      (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg) z B=
      (p z:ℂ)*actualReferenceFiberOfSpectrum n hn g hg z B:=by
  rw [ae_all_iff]
  intro B
  by_cases hc:B.card=n
  · let B0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hc])⟩,hc⟩
    let q:=actualJointOrbitEquiv n B0
    filter_upwards [actualPhysicalBoundedSpectrum_ae n hn p hp hb g hg q.1] with z hz
    unfold actualReferenceFiberOfSpectrum actualCovariantFiber
    rw [dif_pos hc,dif_pos hc]
    change mFourier (-jointIndexEquiv.symm q.2) z*(jointMomentumSpectrum (physicalJointSeq n
      (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg) q.1)) z=
      (p z:ℂ)*(mFourier (-jointIndexEquiv.symm q.2) z*jointMomentumSpectrum (physicalJointSeq n g hg q.1) z)
    rw [hz];ring
  · apply Eventually.of_forall
    intro z
    unfold actualReferenceFiberOfSpectrum actualCovariantFiber
    rw [dif_neg hc,dif_neg hc,mul_zero]

theorem actualBulkFiberPair_realScale_left (n:ℕ) (v:Site) (s:ℝ) (f g:Finset Site→ℂ):
    actualBulkFiberPair n v (fun B=>(s:ℂ)*f B) g=(s:ℂ)*actualBulkFiberPair n v f g:=by
  unfold actualBulkFiberPair
  rw [←tsum_mul_left]
  apply tsum_congr;intro B;ring

theorem actualBulkFiberPair_realScale_right (n:ℕ) (v:Site) (s:ℝ) (f g:Finset Site→ℂ):
    actualBulkFiberPair n v f (fun B=>(s:ℂ)*g B)=(s:ℂ)*actualBulkFiberPair n v f g:=by
  have hs:star (s:ℂ)=(s:ℂ):=by change (starRingEnd ℂ) (s:ℂ)=_;exact Complex.conj_ofReal s
  unfold actualBulkFiberPair
  rw [←tsum_mul_left]
  apply tsum_congr;intro B;rw [star_mul,hs];ring

#print axioms actualReferenceBoundedFiberScalar
#print axioms actualBulkFiberPair_realScale_right
end
end ASEPTwoPin
