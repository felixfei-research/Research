import ASEPActualPalmMarkedRawJumpBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedEnvCylinderJumpLeftBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
      |actualPalmMarkedEnvMartingale ρ p V g t.toNNReal a-L|≤2*‖actualPalmMarkedEnvCylinder ρ V g‖:=by
  filter_upwards [actualPalmMarkedEnvMartingaleLeftLimitAE ρ hρ hρ1 p hp hpos V g,
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha hI
  intro t ht
  obtain ⟨L,hL⟩:=ha t ht
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let C:=fun v:ℝ=>actualPalmMarkedSupIntegrated G 0 v.toNNReal a
  let M:=fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a
  have hC:Tendsto C (𝓝[<] t) (𝓝 (C t)):=
    ((actualPalmMarkedSupIntegratedLipschitz G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD:Tendsto (fun v:ℝ=>|M t-M v+C t-C v|) (𝓝[<] t) (𝓝 |M t-L+C t-C t|):=
    (((tendsto_const_nhds.sub hL).add tendsto_const_nhds).sub hC).abs
  have hBound (v:ℝ):|M t-M v+C t-C v|≤2*‖F‖:=by
    unfold M C actualPalmMarkedEnvMartingale
    dsimp only
    rw [hI,hI]
    have he:((F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-actualPalmMarkedSupIntegrated G 0 t.toNNReal a)-
        ((F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-actualPalmMarkedSupIntegrated G 0 v.toNNReal a)+
        actualPalmMarkedSupIntegrated G 0 t.toNNReal a-actualPalmMarkedSupIntegrated G 0 v.toNNReal a=
      (F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re:=by ring
    rw [he]
    have ht':|(F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    have hv':|(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨L,hL,?_⟩
  have H:=le_of_tendsto hD (Eventually.of_forall hBound)
  rw [show M t-L+C t-C t=M t-L by ring] at H
  exact H

theorem actualPalmMarkedCorrectedCylinderJumpLeftBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>actualPalmMarkedCorrectedCylinderMartingale ρ p k V g v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
      |actualPalmMarkedCorrectedCylinderMartingale ρ p k V g t.toNNReal a-L|≤
        (∑i:Fin 4,|actualPalmMarkedAxisJumpWeight k i|)+2*‖actualPalmMarkedEnvCylinder ρ V g‖:=by
  filter_upwards [actualPalmMarkedRawJumpLeftBound ρ hρ hρ1 p hp hpos k,actualPalmMarkedEnvCylinderJumpLeftBound ρ hρ hρ1 p hp hpos V g] with a ha hb
  intro t ht
  obtain ⟨L,hL,hA⟩:=ha t ht
  obtain ⟨H,hH,hB⟩:=hb t ht
  refine ⟨L+H,hL.add hH,?_⟩
  unfold actualPalmMarkedCorrectedCylinderMartingale
  rw [show actualPalmMarkedAxisRawMartingale p k t.toNNReal a+actualPalmMarkedEnvMartingale ρ p V g t.toNNReal a-(L+H)=
     (actualPalmMarkedAxisRawMartingale p k t.toNNReal a-L)+(actualPalmMarkedEnvMartingale ρ p V g t.toNNReal a-H) by ring]
  exact (abs_add_le _ _).trans (add_le_add hA hB)
#print axioms actualPalmMarkedEnvCylinderJumpLeftBound
#print axioms actualPalmMarkedCorrectedCylinderJumpLeftBound
end
end ASEPTwoPin
