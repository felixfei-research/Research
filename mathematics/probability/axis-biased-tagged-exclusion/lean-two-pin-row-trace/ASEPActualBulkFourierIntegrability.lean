import ASEPActualBulkOrbitPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

def actualBulkFiberPairTerm (n:ℕ) (v:Site) (f g:Finset Site→ℂ) (B:ActualBulkChildPair n v):ℂ:=
  star (g B.val)*(f (B.val.erase v)-f (B.val.erase (0,0)))

theorem actualBulkFiberPairTerm_aestronglyMeasurable (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0))
    (f g:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (hg:Summable fun X=>‖g X‖^2) (B:ActualBulkChildPair n v):
    AEStronglyMeasurable (fun z:UnitTorus2=>actualBulkFiberPairTerm n v
      (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z) B) volume:=by
  let U:=actualBulkParentGradientSeq n hn v B f hf
  let V:=actualBulkChildLineSeq n v B g hg
  have h:(fun z:UnitTorus2=>star (jointMomentumSpectrum V z)*jointMomentumSpectrum U z)=ᵐ[volume]
    (fun z=>actualBulkFiberPairTerm n v (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z) B):=by
    filter_upwards [actualReferenceSpectrum_line (n+1) (by omega) g hg B.val B.property.1,
      actualReferenceSpectrum_marked n hn f hf (B.val.erase v) (by rw [Finset.card_erase_of_mem B.property.2.2,B.property.1,Nat.add_sub_cancel]) (0,0) v] with z hzC hzP
    change jointMomentumSpectrum V z=actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z B.val at hzC
    change jointMomentumSpectrum U z=actualReferenceFiberOfSpectrum n hn f hf z (B.val.erase v)-actualReferenceFiberOfSpectrum n hn f hf z (swapSet (0,0) v (B.val.erase v)) at hzP
    unfold actualBulkFiberPairTerm
    rw [hzC,hzP,actualBulkParentSwap n v hv B]
  exact (((Lp.memLp (jointMomentumSpectrum V)).aestronglyMeasurable.star).mul ((Lp.memLp (jointMomentumSpectrum U)).aestronglyMeasurable)).congr h

theorem actualBulkFiberPairTermAbsMass (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ):
    (∑'B:ActualBulkChildPair n v,‖actualBulkFiberPairTerm n v f g B‖ₑ)≤
      actualFiberEnergy n f+actualFiberPairSq (n+1) g v:=by
  have hterm:∀B:ActualBulkChildPair n v,‖actualBulkFiberPairTerm n v f g B‖ₑ≤
      ENNReal.ofReal (‖f (B.val.erase v)-f (B.val.erase (0,0))‖^2)+ENNReal.ofReal (‖g B.val‖^2):=by
    intro B
    rw [←ofReal_norm,actualBulkFiberPairTerm,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖g B.val‖-‖f (B.val.erase v)-f (B.val.erase (0,0))‖)])
  apply (ENNReal.tsum_le_tsum hterm).trans
  rw [ENNReal.tsum_add,actualBulkChildPairMass n v hv g]
  exact add_le_add_right (actualBulkParentGradientMass n v hv hvN f) _

theorem actualBulkFiberPairTermIntegralSumFinite (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (hg:Summable fun X=>‖g X‖^2)
    (hE:complexExchangeEnergy n f≠⊤):
    (∑'B:ActualBulkChildPair n v,∫⁻z:UnitTorus2,‖actualBulkFiberPairTerm n v
      (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z) B‖ₑ)≠⊤:=by
  let F:=fun z=>actualReferenceFiberOfSpectrum n hn f hf z
  let G:=fun z=>actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z
  let Q:=fun B:ActualBulkChildPair n v=>fun z:UnitTorus2=>actualBulkFiberPairTerm n v (F z) (G z) B
  have hm:∀B,AEMeasurable (fun z=>‖Q B z‖ₑ) volume:=fun B=>(actualBulkFiberPairTerm_aestronglyMeasurable n hn v hv f g hf hg B).aemeasurable.enorm
  rw [←lintegral_tsum hm]
  have hGm:(∫⁻z:UnitTorus2,actualFiberMass (n+1) (G z))≠⊤:=by
    rw [actualReferenceMassDirectIntegral]
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hle:∀z:UnitTorus2, (∑' B:ActualBulkChildPair n v,‖Q B z‖ₑ)≤
      actualFiberEnergy n (F z)+(((n+1)*n:ℕ):ℝ≥0∞)*actualFiberMass (n+1) (G z):=by
    intro z
    apply (actualBulkFiberPairTermAbsMass n v hv hvN (F z) (G z)).trans
    apply add_le_add_left
    have hc:actualFiberCovariant (fun p=>mFourier (-p) z) (G z):=actualReferenceSpectrum_covariant (n+1) (by omega) g hg z
    simpa using actualFiberPairSq_le_mass (n+1) (by omega) (fun p=>mFourier (-p) z) (G z) hc (fun p=>mFourier_point_norm (-p) z) v
  apply ne_top_of_le_ne_top _ (lintegral_mono hle)
  rw [lintegral_add_left' (actualReferenceFiberEnergy_measurable n hn f hf),lintegral_const_mul' _ _ (by finiteness),actualReferenceEnergyDirectIntegral]
  exact ENNReal.add_ne_top.mpr ⟨hE,ENNReal.mul_ne_top (by finiteness) hGm⟩

#print axioms actualBulkFiberPairTermIntegralSumFinite
end
end ASEPTwoPin
