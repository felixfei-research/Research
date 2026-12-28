import ASEPActualDegreeOneCloudEnergyCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure ( AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceZeroDegree (g:Finset Site→ℂ):complexExchangeEnergy 0 g=0:=by
  unfold complexExchangeEnergy
  rw [show (fun e:(Site×Site)×Finset Site=>if neighbor e.1.1 e.1.2 ∧ e.2.card=0 then ENNReal.ofReal (‖g e.2-g (swapSet e.1.1 e.1.2 e.2)‖^2) else 0)=(fun _=>0) by
    funext e
    split_ifs with h
    · have he:e.2=∅:=Finset.card_eq_zero.mp h.2
      simp [he,swapSet]
    · rfl]
  simp

theorem actualDegreeOneTrueEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u:JointOrbitSeq) (v:GlobalCloudL2)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u)) v (Ici 0) 0):
    ENNReal.ofReal (-(inner ℂ (actualDegreeOneCloudLp u) v).re)≤
      (2*actualPalmReferenceUpperConstant p)*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u):=by
  have h:=actualPalmConstructedFiniteDegreeTrueReferenceUpper ρ hρ hρ1 p hp hpos 1 (actualDegreeOneCloudLp u) v (actualDegreeOneCloudLp_degree _) hv
  rw [←actualPalmFiniteDegreeWeightedReferenceEq 1 _ (actualDegreeOneCloudLp_degree _)] at h
  unfold actualPalmFiniteDegreeWeightedReference at h
  rw [Finset.sum_range_succ,Finset.sum_range_one,actualReferenceZeroDegree,mul_zero,zero_add] at h
  norm_num at h
  change ENNReal.ofReal (-(inner ℂ (actualDegreeOneCloudLp u) v).re)≤actualPalmReferenceUpperConstant p*(2*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)) at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem actualPalmTaggedCorrectorTrueEnergyPairBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam mu:ℝ) (hlam:0<lam) (hmu:0<mu) (k:Fin 2)
    (vl vm:GlobalCloudL2)
    (hl:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualPalmTaggedCorrectorCloudAllMass lam ρ p k)) vl (Ici 0) 0)
    (hm:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualPalmTaggedCorrectorCloudAllMass mu ρ p k)) vm (Ici 0) 0):
    ENNReal.ofReal (- (inner ℂ (actualPalmTaggedCorrectorCloudAllMass lam ρ p k-actualPalmTaggedCorrectorCloudAllMass mu ρ p k) (vl-vm)).re)≤
      (16*actualPalmReferenceUpperConstant p)*((∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)):=by
  let l:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  let m:=actualPalmTaggedCorrectorSequence mu ρ hmu p k
  have hel:actualPalmTaggedCorrectorCloudAllMass lam ρ p k=actualDegreeOneCloudLp l:=by
    unfold actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass
    rw [dif_pos hlam]
  have hem:actualPalmTaggedCorrectorCloudAllMass mu ρ p k=actualDegreeOneCloudLp m:=by
    unfold actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass
    rw [dif_pos hmu]
  rw [hel] at hl
  rw [hem] at hm
  rw [hel,hem,←actualDegreeOneCloudLp_sub]
  have hd:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp (l-m))) (vl-vm) (Ici 0) 0:=by
    simpa only [actualDegreeOneCloudLp_sub,map_sub] using hl.sub hm
  apply (actualDegreeOneTrueEnergyBound ρ hρ hρ1 p hp hpos (l-m) (vl-vm) hd).trans
  apply (mul_le_mul_left' (actualPalmTaggedCorrectorReferencePairBound lam mu ρ hlam hmu p k) _).trans_eq
  ring

#print axioms actualReferenceZeroDegree
#print axioms actualDegreeOneTrueEnergyBound
#print axioms actualPalmTaggedCorrectorTrueEnergyPairBound
end
end ASEPTwoPin
