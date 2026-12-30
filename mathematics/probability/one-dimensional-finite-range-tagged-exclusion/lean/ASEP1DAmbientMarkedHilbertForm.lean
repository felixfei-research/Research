import ASEP1DLineGraphUnique
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineAmbientGeneratorEnergy_eq (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS p hp L hL hZ F))=
      ambientFiniteEnergy ρ hρ hρ1 S p (R+L) F.1:=by
  rw [lineGenerator_energyIdentity false S hS ρ hρ hρ1 p hp hpos L R hL hR hZ F hF]
  unfold lineArrowSquare ambientFiniteEnergy
  simp only [Bool.false_eq_true,if_false]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [integral_const_mul,integral_finset_sum]
    intro u hu
    obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
    exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (orderArrowUpdate_measurable u z) measurable_id
  · intro z hz
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro u hu
    obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
    exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (orderArrowUpdate_measurable u z) measurable_id
theorem lineMarkedAmbient_cylinderHilbertEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F:LineCylinderSpace):
    δ*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS0 p hp L hL hZ F)))≤
      (2*δ+2*restoreEnergyConstant S p L)*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ F))) :=by
  let R:=physicalCylinderRadius F
  have hR:=physicalCylinderRadius_spec F
  rw [lineAmbientGeneratorEnergy_eq S hS0 ρ hρ hρ1 p hp hpos L R hL hR.1 hZ F hR.2,lineMarkedGeneratorEnergy_eq S hS0 ρ hρ hρ1 p hp hpos L R hL hR.1 hZ F hR.2]
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  exact ambientMarked_cylinderFormComparison ρ hρ hρ1 S p hp δ hδ hS hP hS0 L R hL hR.1 hZ F.1 hM C hC hR.2
#print axioms lineAmbientGeneratorEnergy_eq
#print axioms lineMarkedAmbient_cylinderHilbertEnergy
end
end ASEP1D
