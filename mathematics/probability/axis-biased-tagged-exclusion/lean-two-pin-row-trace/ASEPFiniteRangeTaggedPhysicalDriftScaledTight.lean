import ASEPActualPalmTaggedPhysicalDriftScaledTight
import ASEPFiniteRangeTaggedProxyDisplacementPathApprox
import ASEPFiniteRangeGraphStrongMartingaleScaledModulus
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeTaggedPhysicalDriftScaledTight (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q0:Fin 4→ℝ) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q0 i≠0)
    (q:ℕ→GlobalCloudL2×GlobalCloudL2) (hq:∀n,q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hfirst:∀n,(q n).1=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q0 k)
    (u:ASEPFiniteRangeArrowL2 D) (l:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (q n) (hq n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(q n).2) atTop (𝓝 l)) (b:GlobalCloudL2)
    (B:ℝ) (hB:0≤B) (hDual:∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ b g.1‖≤B*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hMove:∀δ:ℝ,0<δ→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (asepFiniteRangeDriftCloud ρ D p k+(q n).2-(actualPalmCorrectorGridMass n:ℂ) • (q n).1-b) g.1‖≤δ*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖):
    actualPalmScaledModulusTight (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      (fun _ t a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a)
      actualPalmTaggedProxyHorizon:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let T:=actualPalmTaggedProxyHorizon
  let M:=fun n=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (q n)
    (hq n)
  let F:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp b)
  let X:=fun _ :ℕ=>fun t a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a
  let Y:=fun n t a=>M n t a+F t a
  have hM:actualPalmScaledModulusTight μ M T:=by
    apply actualPalmScaledModulusTightFromBound μ M T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    obtain ⟨C,hC,H⟩:=asepFiniteRangeGraphStrongMartingaleScaledModulus D hD ρ hρ hρ1 p hp hpos q hq u l hU hL δ hδ
    exact ⟨C,hC,by filter_upwards [H] with n hn;exact fun m hm ε hε=>hn (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε⟩
  have hF:actualPalmScaledModulusTight μ (fun _=>F) T:=by
    apply actualPalmScaledModulusTightFromBound μ (fun _=>F) T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    let d:=Real.sqrt (δ/128)
    have hd:0<d:=Real.sqrt_pos.mpr (by positivity)
    obtain ⟨C,hC,H⟩:=asepFiniteRangeCloudDualScaledModulus D hD hSym ρ hρ hρ1 p hp hpos (actualPalmRealLp b) (actualPalmRealLpIdempotent b) (2*B) (asepFiniteRangeCoreDualRealSymmetric D hD hSym ρ hρ hρ1 p hp hpos b B hB hDual) d hd
    refine ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>?_⟩
    have h:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
    rw [show d^2=δ/128 from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by norm_num: (128:ℝ)≠0)] at h
    exact h
  apply actualPalmScaledModulusTightTransfer μ X Y T (actualPalmScaledModulusTightAdd μ M (fun _=>F) T hM hF)
  intro ε hε
  unfold actualPalmScaledPathDifferenceEvent X Y T
  simp_rw [actualPalmTaggedProxyHorizonSqrt]
  exact asepFiniteRangeTaggedProxyDisplacementPathApprox D hD hSym ρ hρ hρ1 p hp hpos q0 k hv q hq hfirst u l hU hL b hMove ε hε

#print axioms asepFiniteRangeTaggedPhysicalDriftScaledTight
end
end ASEPTwoPin
