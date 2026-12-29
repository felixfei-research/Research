import ASEPFiniteRangeMarkedEnergyCauchyPathSubsequence
import ASEPActualPalmMarkedUniformPathCompletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedEnergyCauchyUniformPathLimit (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))<ε):
    ∃r:ℕ→ℕ,StrictMono r∧
      ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
        let F:=fun n t=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a
        (∀t:NNReal,CauchySeq (fun n=>F n t))∧
          ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|F n t-actualPalmPointwiseRealLimit F t|≤ε:=by
  obtain ⟨r,hr,H⟩:=asepFiniteRangeMarkedEnergyCauchyPathSubsequence D hD ρ hρ hρ1 p hp hpos V g hg hReal hC
  refine ⟨r,hr,?_⟩
  filter_upwards [H] with a ha
  exact actualPalmGeometricPathLimitUniform _ ha

#print axioms asepFiniteRangeMarkedEnergyCauchyUniformPathLimit
end
end ASEPTwoPin
