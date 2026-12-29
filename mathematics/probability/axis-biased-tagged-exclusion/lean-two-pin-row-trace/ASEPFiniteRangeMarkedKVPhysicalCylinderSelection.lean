import ASEPFiniteRangeRealPhysicalResolvent
import ASEPActualPalmMarkedKVPhysicalCylinderSelection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeTaggedKVRealCylinderSelection (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      ∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n))
        (asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k))<
         (actualPalmMarkedKVMass n)^2:=by
  let a:=fun n=>asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k)
  have H:∀n:ℕ,∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)∧
      dist (actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg) (a n)<(actualPalmMarkedKVMass n)^2:=by
    intro n
    obtain ⟨V,g,hg,hR,hA⟩:=asepFiniteRangeTaggedPhysicalResolventRealCylinderApproximation D hD ρ hρ hρ1 p hp hpos _ (actualPalmMarkedKVMassPositive n) k
    obtain ⟨m,hm⟩:=(Metric.tendsto_nhds.mp hA _ (sq_pos_of_pos (actualPalmMarkedKVMassPositive n))).exists
    exact ⟨V m,g m,hg m,hR m,hm⟩
  choose V g hg hR hA using H
  exact ⟨V,g,hg,hR,hA⟩

#print axioms asepFiniteRangeTaggedKVRealCylinderSelection
end
end ASEPTwoPin
