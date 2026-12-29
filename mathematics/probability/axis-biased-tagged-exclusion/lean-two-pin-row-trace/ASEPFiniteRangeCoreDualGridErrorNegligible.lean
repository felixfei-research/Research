import ASEPFiniteRangeCoreDualAdditiveScaledMaximal
import ASEPActualPalmTaggedPhysicalDriftScaledTight
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualGridErrorNegligible (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (B:ℕ→GlobalCloudL2) (b:GlobalCloudL2)
    (hMove:∀δ:ℝ,0<δ→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (B n-b) g.1‖≤δ*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤actualPalmTaggedProxyHorizon n∧ε*actualPalmCorrectorGridScale n <
      |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (B n-b) t a| }) atTop (𝓝 0):=by
  intro μ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases htop:ζ=⊤
  · exact Eventually.of_forall fun _=>htop ▸ le_top
  have hζr:0<ζ.toReal:=ENNReal.toReal_pos hζ.ne' htop
  let C:=Real.sqrt (ζ.toReal*ε^2/256)
  have hC:0<C:=Real.sqrt_pos.mpr (by positivity)
  filter_upwards [hMove C hC] with n hn
  have H:=asepFiniteRangeCoreDualAdditiveScaledMaximal D hD hSym ρ hρ hρ1 p hp hpos (B n-b) C hC.le hn
    (actualPalmTaggedProxyHorizon n) (actualPalmTaggedProxyHorizonPositive n) ε hε
  rw [actualPalmTaggedProxyHorizonSqrt] at H
  apply H.trans
  rw [←ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  rw [show C^2=ζ.toReal*ε^2/256 from Real.sq_sqrt (by positivity)]
  field_simp <;> norm_num

#print axioms asepFiniteRangeCoreDualGridErrorNegligible
end
end ASEPTwoPin
