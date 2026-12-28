import ASEPActualDegreeOneTaggedCorrectorSequence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmTaggedCorrectorAllMass (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):JointOrbitSeq:=
  if hlam:0<lam then actualPalmTaggedCorrectorSequence lam ρ hlam p k else 0

theorem actualPalmTaggedCorrectorPositiveMassLimit (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>ENNReal.ofReal (lam*‖actualPalmTaggedCorrectorAllMass lam ρ p k‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  apply Tendsto.congr' _ (actualPalmTaggedDegreeOneTransportLimits ρ hρ p k hv).1
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have h:0<lam:=hlam
  rw [ENNReal.ofReal_mul h.le,actualPalmTaggedCorrectorAllMass,dif_pos h,actualPalmTaggedCorrectorSequenceMass]

#print axioms actualPalmTaggedCorrectorPositiveMassLimit
end
end ASEPTwoPin
