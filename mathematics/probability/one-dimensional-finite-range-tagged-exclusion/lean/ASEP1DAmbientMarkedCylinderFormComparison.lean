import ASEP1DAmbientMarkedFormComparison
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedCylinderArrow_farIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (N:ℤ) (hN:0≤N) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport N F) (u z:ℤ) (hz:z≠0) (hFar:N+|z| < |u|):
    (∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)=0:=by
  have H:markedArrowCost u z F=ᵐ[palmMeasure ρ hρ hρ1](fun _=>0):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    unfold markedArrowCost
    rw [markedRestore_far η ⟨hr,hl⟩ u z hz (by omega),orderArrowUpdate_farPhysical N F hF hN η u z hFar]
    ring
  rw [integral_congr_ae H,integral_zero]
theorem markedCylinderEnergy_stable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ)
    (hS0:0∉S) (N L R T:ℤ) (hN:0≤N) (hZ:∀z∈S,|z|≤L) (hR:N+L≤R) (hT:R≤T)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport N F):
    markedFiniteEnergy ρ hρ hρ1 S p R F=markedFiniteEnergy ρ hρ hρ1 S p T F:=by
  unfold markedFiniteEnergy
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_subset
  · intro u hu;rw [Finset.mem_Icc] at hu ⊢;omega
  · intro u hu hn
    have hh:R < |u|:=by rw [Finset.mem_Icc,←abs_le] at hn;omega
    exact markedCylinderArrow_farIntegral ρ hρ hρ1 N hN F hF u z (fun h=>hS0 (h ▸ hz)) (by linarith [hZ z hz])
theorem ambientMarked_cylinderFormComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L N:ℤ) (hL:0≤L) (hN:0≤N) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (hSupport:orderPhysicalSupport N F):
    δ*ambientFiniteEnergy ρ hρ hρ1 S p (N+L) F≤
      (2*δ+2*restoreEnergyConstant S p L)*markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
  have H:=ambientMarked_finiteFormComparison ρ hρ hρ1 S p hp δ hδ hS hP hS0 L (N+L) hL hZ F hF C hC
  rw [←markedCylinderEnergy_stable ρ hρ hρ1 S p hS0 N L (N+L) _ hN hZ le_rfl (le_max_left _ _) F hSupport] at H
  exact H
#print axioms markedCylinderArrow_farIntegral
#print axioms markedCylinderEnergy_stable
#print axioms ambientMarked_cylinderFormComparison
end
end ASEP1D
