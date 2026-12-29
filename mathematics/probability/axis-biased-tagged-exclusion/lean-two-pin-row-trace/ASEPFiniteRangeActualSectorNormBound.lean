import ASEPFiniteRangeActualFullDualKVStep
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeActualSectorNormBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i)
    (C:ℝ) (hC:0≤C)
    (hcomp:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1‖≤
      C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u‖*
        ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v‖)
    (B:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hB:∀u v:asepFiniteRangeCommonCylinderCore,
      inner ℂ (B (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos u)).1
        (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v)=
      inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1):
    ‖B‖≤C:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro b
  have hd:=asepFiniteRangeCommonCylinderEnergyLiftDense ρ hρ hρ1 D hD p hp hpos b
  have hc:IsClosed {x|‖B x‖≤C*‖x‖}:=isClosed_le B.continuous.norm (continuous_const.mul continuous_norm)
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
  let T:=asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos
  change ‖(B (T u)).1‖≤C*‖G u‖
  have he:(B (T u)).1∈(LinearMap.range G).topologicalClosure:=by
    unfold G
    rw [asepFiniteRangeCommonCylinderEnergyDense ρ hρ hρ1 D hD p hp hpos]
    exact (B (T u)).2
  exact asepEnergyRieszBound G (B (T u)).1 he (C*‖G u‖) (mul_nonneg hC (norm_nonneg _))
    (fun v=>by unfold G T;rw [hB];exact hcomp u v)

#print axioms asepFiniteRangeActualSectorNormBound
end
end ASEPTwoPin
