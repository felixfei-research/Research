import ASEPActualDegreeOneReferenceOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneCloudLp_smul (c:ℂ) (u:JointOrbitSeq):
    actualDegreeOneCloudLp (c • u)=c • actualDegreeOneCloudLp u:=by
  apply Subtype.ext
  funext B
  change actualDegreeOneCloudCoeff (c • u) B=c*actualDegreeOneCloudCoeff u B
  by_cases h:B.card=1
  · simp only [actualDegreeOneCloudCoeff,dif_pos h,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  · simp [actualDegreeOneCloudCoeff,h]

def actualPalmTaggedDriftCloud (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):GlobalCloudL2:=
  actualDegreeOneCloudLp (actualPalmTaggedDriftSequence ρ p k)

theorem actualPalmTaggedDriftCloudExact (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (B:Finset Site):
    actualPalmTaggedDriftCloud ρ p k B=actualPalmTaggedDriftCoeff ρ p k B:=by
  change actualDegreeOneCloudCoeff (actualPalmTaggedDriftSequence ρ p k) B=_
  by_cases h:B.card=1
  · obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp h
    rw [actualDegreeOneCloudCoeff_singleton,actualPalmTaggedDriftSequenceExact]
  · rw [actualPalmTaggedDriftCoeffDegree _ _ _ _ h];simp [actualDegreeOneCloudCoeff,h]

def actualPalmTaggedReferenceGenerator (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):GlobalCloudL2:=
  actualDegreeOneCloudLp (actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) (actualPalmTaggedCorrectorAllMass lam ρ p k))

def actualPalmTaggedCorrectorResidual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):GlobalCloudL2:=
  actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k-actualPalmTaggedReferenceGenerator lam ρ p k

theorem actualPalmTaggedResidualEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (k:Fin 2):
    actualPalmTaggedDriftCloud ρ p k+actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k=
      (lam:ℂ) • actualPalmTaggedCorrectorCloudAllMass lam ρ p k+actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k:=by
  unfold actualPalmTaggedDriftCloud actualPalmTaggedCorrectorResidual actualPalmTaggedReferenceGenerator actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass
  rw [dif_pos hlam,actualPalmTaggedCorrectorReferenceEquation lam ρ hlam p k,actualDegreeOneCloudLp_sub,actualDegreeOneCloudLp_smul]
  abel

theorem actualPalmTaggedResidualDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):
    actualDegreeAtMost 2 (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k):=by
  intro B hB
  unfold actualPalmTaggedCorrectorResidual
  rw [lp.coeFn_sub,Pi.sub_apply,(actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lam k).2 B hB]
  have hz:actualPalmTaggedReferenceGenerator lam ρ p k B=0:=actualDegreeOneCloudLp_degree _ B (by omega)
  rw [hz,sub_self]

#print axioms actualDegreeOneCloudLp_smul
#print axioms actualPalmTaggedDriftCloudExact
#print axioms actualPalmTaggedResidualEquation
#print axioms actualPalmTaggedResidualDegree
end
end ASEPTwoPin
