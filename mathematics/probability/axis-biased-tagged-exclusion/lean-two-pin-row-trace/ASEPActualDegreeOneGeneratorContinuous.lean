import ASEPActualDegreeOneTrueSingletonResidualDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneTrueGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u:JointOrbitSeq):GlobalCloudL2:=
  (actualPalmConstructedFiniteDegreeGenerator ρ hρ hρ1 p hp hpos 1 (actualDegreeOneCloudLp u) (actualDegreeOneCloudLp_degree u)).choose

theorem actualDegreeOneTrueGeneratorSpec (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u:JointOrbitSeq):
    HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u))
      (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u) (Ici 0) 0∧
    actualDegreeAtMost 2 (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u) ∧
    ‖actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u‖≤52*(∑j:Fin 4,|p j|)*‖u‖:=by
  unfold actualDegreeOneTrueGenerator
  have h:‖actualDegreeOneCloudLp u‖=‖u‖:=by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (actualDegreeOneCloudNormSq u)
  have hspec:=(actualPalmConstructedFiniteDegreeGenerator ρ hρ hρ1 p hp hpos 1 (actualDegreeOneCloudLp u) (actualDegreeOneCloudLp_degree u)).choose_spec
  norm_num [h] at hspec ⊢
  exact hspec

theorem actualDegreeOneCloudEmbeddingIsometry:Isometry (actualDegreeOneCloudLp:JointOrbitSeq→GlobalCloudL2):=by
  apply Isometry.of_dist_eq
  intro u w
  rw [dist_eq_norm,dist_eq_norm,←actualDegreeOneCloudLp_sub]
  have h:=actualDegreeOneCloudNormSq (u-w)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem actualDegreeOneTrueGeneratorSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u w:JointOrbitSeq):
    actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos (u-w)=
      actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u-actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos w:=by
  have hu:=(actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos u).1
  have hw:=(actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos w).1
  have huv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp (u-w)))
    (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u-actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos w) (Ici 0) 0:=by
    simpa only [actualDegreeOneCloudLp_sub,map_sub] using hu.sub hw
  exact ((actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos (u-w)).1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (huv.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem actualDegreeOneTrueGeneratorContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    Continuous (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos):=by
  let C:ℝ:=52*(∑i:Fin 4,|p i|)
  have hC:0≤C:=by unfold C;positivity
  have hLip:LipschitzWith ⟨C,hC⟩ (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos):=by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    rw [dist_eq_norm,dist_eq_norm,←actualDegreeOneTrueGeneratorSub]
    exact (actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos (u-w)).2.2
  exact hLip.continuous

#print axioms actualDegreeOneTrueGeneratorContinuous
#print axioms actualDegreeOneCloudEmbeddingIsometry
end
end ASEPTwoPin
