import ASEPFiniteRangeCommonCylinderCore
import ASEPActualPalmEnergyBoundedFactor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeCommonCylinderGradient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeCommonCylinderCore→ₗ[ℂ] ASEPFiniteRangeArrowL2 D:=
  (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos).comp
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos)

theorem asepFiniteRangeCommonCylinderGradientEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:asepFiniteRangeCommonCylinderCore):
    ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos f‖^2=
      2*actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1:=
  asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos _ (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).2

theorem asepFiniteRangeCommonCylinderGradientCoeffs (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:asepFiniteRangeCommonCylinderCore) (e:ASEPFiniteRangeArrowIndex D):
    asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos f e=
      asepFiniteRangeArrowGradientCoeff ρ D p f.1 e:=by
  change asepFiniteRangeArrowGradientCoeff ρ D p (asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose.1 e=_
  rw [(asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose_spec.2]

theorem asepFiniteRangePhysicalFormComparisonFactor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p q:Site→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈E,q i)
    (C:ℝ) (hC:0≤C)
    (hcomp:∀f:asepFiniteRangeCommonCylinderCore,
      actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 E hE q hq hqpos f).1≤
      C^2*actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1):
    let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
    let T:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 E hE q hq hqpos
    ∃S:(LinearMap.range G).topologicalClosure→L[ℂ] ASEPFiniteRangeArrowL2 E,∀f,
      S ⟨G f,(LinearMap.range G).le_topologicalClosure ⟨f,rfl⟩⟩=T f:=by
  intro G T
  apply actualLinearMapRangeBoundedFactor G T C hC
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,asepFiniteRangeCommonCylinderGradientEnergy,asepFiniteRangeCommonCylinderGradientEnergy]
  nlinarith only [hcomp f]

#print axioms asepFiniteRangeCommonCylinderGradientEnergy
#print axioms asepFiniteRangeCommonCylinderGradientCoeffs
#print axioms asepFiniteRangePhysicalFormComparisonFactor
end
end ASEPTwoPin
