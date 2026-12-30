import ASEP1DAmbientMarkedCylinderFormComparison
import ASEP1DAmbientMarkedFormComparisonGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientMarked_cylinderFormComparison_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L N:ℤ) (hL:0≤L) (hN:0≤N) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (hSupport:orderPhysicalSupport N F):
    δ*ambientFiniteEnergy ρ hρ hρ1 S p (N+L) F≤
      (2*δ+2*restoreEnergyConstant_general S p δ L)*markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
  have H:=ambientMarked_finiteFormComparison_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L (N+L) hL hZ F hF C hC
  rw [←markedCylinderEnergy_stable ρ hρ hρ1 S p hS0 N L (N+L) _ hN hZ le_rfl (le_max_left _ _) F hSupport] at H
  exact H
#print axioms ambientMarked_cylinderFormComparison_general
end
end ASEP1D
