import ASEPActualPalmPhysicalResolventCorrectionIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def actualPalmGraphEnergy (a:GlobalCloudL2×GlobalCloudL2):ℝ :=
  -(inner ℂ a.1 a.2).re

def actualPalmGraphMassEnergy (lam:ℝ) (a:GlobalCloudL2×GlobalCloudL2):ℝ :=
  lam*‖a.1‖^2+actualPalmGraphEnergy a

theorem actualPalmPhysicalResidualResolventUniformApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀lam:ℝ,∀hlam:0<lam,
      actualPalmGraphMassEnergy lam
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k)-
        actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k))≤ε^2:=by
  filter_upwards [actualPalmResidualResolventDifferenceUniform ρ hρ hρ1 p hp hpos hx hy k hv ε hε] with lm H
  intro lam hlam
  let R:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam
  let f:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k
  let g:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k
  let a:=R (f-g)
  have ha:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam (f-g)
  have h:=H lam hlam a.1 a.2 ha.1 ha.2
  change actualPalmGraphMassEnergy lam (R f-R g)≤ε^2
  rw [←actualPalmPhysicalResolventPairSub ρ hρ hρ1 p hp hpos lam hlam f g]
  exact h

theorem actualPalmGraphEnergyNonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):0≤actualPalmGraphEnergy a:=
  neg_nonneg.mpr (actualPalmClosedGraphNonpositive ρ hρ hρ1 p hp hpos a ha)

theorem actualPalmGraphEnergyNeg (a:GlobalCloudL2×GlobalCloudL2):actualPalmGraphEnergy (-a)=actualPalmGraphEnergy a:=by
  unfold actualPalmGraphEnergy
  change -(inner ℂ (-a.1) (-a.2)).re=_
  simp

theorem actualPalmGraphEnergyParallelogram (a b:GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphEnergy (a+b)+actualPalmGraphEnergy (a-b)=2*actualPalmGraphEnergy a+2*actualPalmGraphEnergy b:=by
  unfold actualPalmGraphEnergy
  change -(inner ℂ (a.1+b.1) (a.2+b.2)).re-(inner ℂ (a.1-b.1) (a.2-b.2)).re=
    2*(-(inner ℂ a.1 a.2).re)+2*(-(inner ℂ b.1 b.2).re)
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

theorem actualPalmGraphEnergyAddBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmGraphEnergy (a+b)≤2*actualPalmGraphEnergy a+2*actualPalmGraphEnergy b:=by
  have h:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (a-b) (Submodule.sub_mem _ ha hb)
  linarith [actualPalmGraphEnergyParallelogram a b]

theorem actualPalmGraphMassEnergyAddBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0≤lam) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmGraphMassEnergy lam (a+b)≤2*actualPalmGraphMassEnergy lam a+2*actualPalmGraphMassEnergy lam b:=by
  have h:=actualPalmGraphEnergyAddBound ρ hρ hρ1 p hp hpos a b ha hb
  have hN:‖(a+b).1‖^2≤2*‖a.1‖^2+2*‖b.1‖^2:=by
    change ‖a.1+b.1‖^2≤_
    apply ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)).trans
    nlinarith [sq_nonneg (‖a.1‖-‖b.1‖)]
  have hh:=mul_le_mul_of_nonneg_left hN hlam
  unfold actualPalmGraphMassEnergy
  nlinarith

#print axioms actualPalmPhysicalResidualResolventUniformApproximation
#print axioms actualPalmGraphEnergyParallelogram
#print axioms actualPalmGraphEnergyAddBound
#print axioms actualPalmGraphMassEnergyAddBound
end
end ASEPTwoPin
