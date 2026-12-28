import ASEPActualDegreeOneCloudEmbedding
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualDegreeOneCloudNormSq (u:JointOrbitSeq):
    ‖actualDegreeOneCloudLp u‖^2=‖u‖^2:=by
  rw [show ‖actualDegreeOneCloudLp u‖^2=∑' B:Finset Site,‖actualDegreeOneCloudCoeff u B‖^2 by
    simpa [actualDegreeOneCloudLp] using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualDegreeOneCloudLp u)]
  rw [show ‖u‖^2=∑' k:Fin 2→ℤ,‖u k‖^2 by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u]
  let S:Set (Finset Site):={B|B.card=1}
  have hs:Function.support (fun B=>‖actualDegreeOneCloudCoeff u B‖^2)⊆S:=by
    intro B hB
    by_contra h
    apply hB
    have h':B.card≠1:=h
    simp [actualDegreeOneCloudCoeff,h']
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' B:{B:Finset Site // B.card=1},‖actualDegreeOneCloudCoeff u B.val‖^2)=_
  rw [←actualDegreeOneCloudEquiv.tsum_eq (fun B:{B:Finset Site // B.card=1}=>‖actualDegreeOneCloudCoeff u B.val‖^2)]
  apply tsum_congr
  intro k
  change ‖actualDegreeOneCloudCoeff u {(k 0,k 1)}‖^2=_
  rw [actualDegreeOneCloudCoeff_singleton]
  have h:actualPalmSiteIndex (k 0,k 1)=k:=by
    funext i;fin_cases i <;> rfl
  rw [h]

def actualPalmTaggedCorrectorCloudAllMass (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):GlobalCloudL2:=
  actualDegreeOneCloudLp (actualPalmTaggedCorrectorAllMass lam ρ p k)

theorem actualPalmTaggedCorrectorCloudMassLimit (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>ENNReal.ofReal (lam*‖actualPalmTaggedCorrectorCloudAllMass lam ρ p k‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  simp only [actualPalmTaggedCorrectorCloudAllMass,actualDegreeOneCloudNormSq]
  exact actualPalmTaggedCorrectorPositiveMassLimit ρ hρ p k hv

theorem actualPalmTaggedCorrectorCloudGeneratorDomain (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):
    ∃v:GlobalCloudL2,HasDerivWithinAt
      (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualPalmTaggedCorrectorCloudAllMass lam ρ p k)) v (Ici 0) 0 ∧
      actualDegreeAtMost 2 v :=by
  obtain ⟨v,hv,hd,_⟩:=actualPalmConstructedFiniteDegreeGenerator ρ hρ hρ1 p hp hpos 1
    (actualPalmTaggedCorrectorCloudAllMass lam ρ p k) (actualDegreeOneCloudLp_degree _)
  exact ⟨v,hv,hd⟩

#print axioms actualDegreeOneCloudNormSq
#print axioms actualPalmTaggedCorrectorCloudMassLimit
#print axioms actualPalmTaggedCorrectorCloudGeneratorDomain
end
end ASEPTwoPin
