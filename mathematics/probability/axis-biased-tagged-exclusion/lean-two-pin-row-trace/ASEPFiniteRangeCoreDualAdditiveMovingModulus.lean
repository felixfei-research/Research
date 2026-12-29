import ASEPFiniteRangeCoreDualAdditiveScaledMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualAdditiveMovingModulus (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:ℕ→GlobalCloudL2) (b:GlobalCloudL2) (C:ℝ) (hC:0≤C)
    (hDual:∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ b g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hMove:∀δ:ℝ,0<δ→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (f n-b) g.1‖≤δ*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (δ:ℝ) (hδ:0<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    ∃A:ℝ,0≤A∧∀ᶠn in atTop,∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent (asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (f n)) T m ε)≤
        ENNReal.ofReal (A*(1/(m:ℝ)+1/(T:ℝ))/((ε/2)/2)^4)+
        ENNReal.ofReal (128*δ^2/((ε/2)/4)^2)+ENNReal.ofReal (256*δ^2/(ε/4)^2):=by
  intro μ
  obtain ⟨A,hA,HA⟩:=asepFiniteRangeCloudDualScaledModulus D hD hSym ρ hρ hρ1 p hp hpos
    (actualPalmRealLp b) (actualPalmRealLpIdempotent b) (2*C)
    (asepFiniteRangeCoreDualRealSymmetric D hD hSym ρ hρ hρ1 p hp hpos b C hC hDual) δ hδ
  refine ⟨A,hA,?_⟩
  filter_upwards [hMove δ hδ] with n hn
  intro T hT m hm ε hε
  let X:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (f n)
  let Y:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp b)
  apply (actualPalmScaledGridModulusTransfer μ X Y T m ε).trans
  apply add_le_add (HA T hT m hm (ε/2) (by positivity))
  have hI:∀ᵐa ∂μ,a∈actualPalmScaledPathDifferenceEvent X Y T (ε/4)→
    a∈{a|∃t:NNReal,t≤T∧ε/4*Real.sqrt (T:ℝ)< |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (f n-b) t a| }:=by
    filter_upwards [asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos (f n) b] with a ha h
    obtain ⟨t,ht,h⟩:=h
    refine ⟨t,ht,?_⟩
    rw [ha t]
    change ε/4*Real.sqrt (T:ℝ) < |X t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 b t a|
    rw [←asepFiniteRangeCloudEnvAdditiveRealProjection D ρ hρ hρ1 b t a]
    exact h
  exact (measure_mono_ae hI).trans (asepFiniteRangeCoreDualAdditiveScaledMaximal D hD hSym ρ hρ hρ1 p hp hpos (f n-b) δ hδ.le hn T hT (ε/4) (by positivity))

#print axioms asepFiniteRangeCoreDualAdditiveMovingModulus
end
end ASEPTwoPin
