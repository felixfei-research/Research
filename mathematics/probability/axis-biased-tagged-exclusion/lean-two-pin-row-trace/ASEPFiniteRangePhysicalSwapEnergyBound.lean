import ASEPFiniteRangeGeneratingPuncturedSupport
import ASEPActualPalmLocalCyclePathBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangePhysicalSwapEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (z:Site) (hz:z≠0) (x:Site) (hx:x≠0) (hy:x+z≠0):
    let f:=actualPalmCylinderLp V g hG
    let d:=actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)
    ‖actualCloudPermutationLp (Equiv.swap (squeezeSite x) (squeezeSite (x+z))) f-f‖≤2*‖d‖:=by
  intro f d
  let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+z))
  have H:actualCloudPermutationLp e f-f=d-actualCloudPermutationLp e d:=by
    apply lp.ext
    funext B
    change g (swapSet (squeezeSite x) (squeezeSite (x+z)) B)-g B=
      actualPalmBulkSiteOperator ρ z x g B-actualPalmBulkSiteOperator ρ z x g (swapSet (squeezeSite x) (squeezeSite (x+z)) B)
    exact asepFiniteRangePhysicalExchangeCoeffIdentity ρ hρ hρ1 V g hG z hz x hx hy B
  rw [H]
  exact (norm_sub_le _ _).trans (by rw [actualCloudPermutationLpNorm];ring_nf;exact le_rfl)

#print axioms asepFiniteRangePhysicalSwapEnergyBound
end
end ASEPTwoPin
