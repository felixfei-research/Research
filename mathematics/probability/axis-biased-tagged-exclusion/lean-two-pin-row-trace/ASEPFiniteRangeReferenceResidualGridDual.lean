import ASEPFiniteRangeCoreDualRealSymmetric
import ASEPActualPalmTaggedCorrectorGridGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeReferenceResidualGridDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i) (hx:0<q 0+q 1) (hy:0<q 2+q 3)
    (hEq:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure≤(actualPalmCylinderGraph ρ q).topologicalClosure)
    (K:ℝ) (hK:0≤K)
    (hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖≤
      K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0):
    let r:=fun n=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 q hq hqpos (actualPalmCorrectorGridMass n) k
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 q hq hqpos k hv
    Tendsto r atTop (𝓝 b)∧
    (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ b g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
    ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (r n-b) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  intro r b
  refine ⟨(actualPalmTaggedResidualLimitStrong ρ hρ hρ1 q hq hqpos k hv).comp actualPalmCorrectorGridMassLimit,?_⟩
  obtain ⟨H,J⟩:=asepFiniteRangeReferenceResidualCoreDualLimit ρ hρ hρ1 D hD p t hp ht hpos htpos q hq hqpos hx hy hEq K hK hcomp k hv
  refine ⟨H,?_⟩
  intro ε hε
  exact actualPalmCorrectorGridMassLimit.eventually (J ε hε)

#print axioms asepFiniteRangeReferenceResidualGridDual
end
end ASEPTwoPin
