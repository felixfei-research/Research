import ASEPFiniteRangeMarkedRawJumpBound
import ASEPActualPalmMarkedCylinderJumpBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedEnvCylinderJumpLeftBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
      |asepFiniteRangeMarkedEnvMartingale D ρ p V g t.toNNReal a-L|≤2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖:=by
  filter_upwards [asepFiniteRangeMarkedEnvMartingaleLeftLimitAE D ρ hρ hρ1 p hp hpos V g,
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha hI
  intro t ht
  obtain ⟨L,hL⟩:=ha t ht
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let C:=fun v:ℝ=>asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a
  let M:=fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a
  have hC:Tendsto C (𝓝[<] t) (𝓝 (C t)):=
    ((asepFiniteRangeMarkedSupIntegratedLipschitz D G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD:Tendsto (fun v:ℝ=>|M t-M v+C t-C v|) (𝓝[<] t) (𝓝 |M t-L+C t-C t|):=
    (((tendsto_const_nhds.sub hL).add tendsto_const_nhds).sub hC).abs
  have hBound (v:ℝ):|M t-M v+C t-C v|≤2*‖F‖:=by
    unfold M C asepFiniteRangeMarkedEnvMartingale
    dsimp only
    rw [hI,hI]
    have he:((F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a)-
        ((F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a)+
        asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a-asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a=
      (F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re:=by ring
    rw [he]
    have ht':|(F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    have hv':|(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨L,hL,?_⟩
  have H:=le_of_tendsto hD (Eventually.of_forall hBound)
  rw [show M t-L+C t-C t=M t-L by ring] at H
  exact H

theorem asepFiniteRangeMarkedCorrectedCylinderJumpLeftBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
      |asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g t.toNNReal a-L|≤
        (∑i:{z:Site // z∈D},|asepFiniteRangeMarkedAxisJumpWeight D k i|)+2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖:=by
  filter_upwards [asepFiniteRangeMarkedRawJumpLeftBound D ρ hρ hρ1 p hp hpos k,asepFiniteRangeMarkedEnvCylinderJumpLeftBound D ρ hρ hρ1 p hp hpos V g] with a ha hb
  intro t ht
  obtain ⟨L,hL,hA⟩:=ha t ht
  obtain ⟨H,hH,hB⟩:=hb t ht
  refine ⟨L+H,hL.add hH,?_⟩
  unfold asepFiniteRangeMarkedCorrectedCylinderMartingale
  rw [show asepFiniteRangeMarkedAxisRawMartingale D p k t.toNNReal a+asepFiniteRangeMarkedEnvMartingale D ρ p V g t.toNNReal a-(L+H)=
     (asepFiniteRangeMarkedAxisRawMartingale D p k t.toNNReal a-L)+(asepFiniteRangeMarkedEnvMartingale D ρ p V g t.toNNReal a-H) by ring]
  exact (abs_add_le _ _).trans (add_le_add hA hB)
#print axioms asepFiniteRangeMarkedEnvCylinderJumpLeftBound
#print axioms asepFiniteRangeMarkedCorrectedCylinderJumpLeftBound
end
end ASEPTwoPin
