import ASEPFiniteRangeActualMarkedTaggedKVTerminalL2
import ASEPActualPalmMarkedCylinderMartingaleRightContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedSupIntegratedLipschitz (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    LipschitzWith ⟨‖G‖,norm_nonneg _⟩ (fun t:NNReal=>asepFiniteRangeMarkedSupIntegrated D G 0 t a):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hB:∀u v:NNReal,u≤v→dist (asepFiniteRangeMarkedSupIntegrated D G 0 u a) (asepFiniteRangeMarkedSupIntegrated D G 0 v a)≤‖G‖*dist u v:=by
    intro u v huv
    have H:=asepFiniteRangeMarkedSupIntegratedAdd D G u (v-u) a
    rw [add_tsub_cancel_of_le huv] at H
    rw [Real.dist_eq,show asepFiniteRangeMarkedSupIntegrated D G 0 u a-asepFiniteRangeMarkedSupIntegrated D G 0 v a= -asepFiniteRangeMarkedSupIntegrated D G u (v-u) a by linarith,abs_neg]
    have he:dist u v=((v:ℝ)-(u:ℝ)):=by
      change |(u:ℝ)-(v:ℝ)|=_
      rw [abs_of_nonpos (by exact sub_nonpos.mpr (show (u:ℝ)≤(v:ℝ) from huv))];ring
    rw [he,←NNReal.coe_sub huv,mul_comm]
    exact asepFiniteRangeMarkedSupIntegratedBound D G u (v-u) a
  rcases le_total s t with h|h
  · exact hB s t h
  · rw [dist_comm s t,dist_comm (asepFiniteRangeMarkedSupIntegrated D G 0 s a) (asepFiniteRangeMarkedSupIntegrated D G 0 t a)]
    exact hB t s h

theorem asepFiniteRangeMarkedEnvMartingaleRightContinuousAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeMarkedEnvMartingale D ρ p V g t.toNNReal a)):=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp,
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha hI
  intro t ht
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have hR: Tendsto (fun v:ℝ=>(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) (𝓝[≥] t)
      (𝓝 (F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re):=by
    have H:= (Complex.continuous_re.comp (actualPalmCylinderEvalContinuous ρ s V g)).continuousAt.tendsto.comp (ha t).1
    change Tendsto (fun v:ℝ=>(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)).re) (𝓝[≥] t)
      (𝓝 (actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) t x)).re) at H
    rw [show (F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re=(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) t x)).re by
      rw [asepFiniteRangeMarkedEnvCylinderEval];change _=_
      congr 1;congr 1;funext x;change actualPalmRightValue _ ((t.toNNReal:NNReal):ℝ) x=_
      rw [Real.coe_toNNReal _ ht]]
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0:0≤v:=ht.trans hv
    rw [asepFiniteRangeMarkedEnvCylinderEval]
    congr 1;congr 1;funext x
    change actualPalmRightValue _ v x=actualPalmRightValue _ ((v.toNNReal:NNReal):ℝ) x
    rw [Real.coe_toNNReal _ hv0]
  have hG: Tendsto (fun v:ℝ=>asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a) (𝓝[≥] t)
      (𝓝 (asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a)):=
    (((asepFiniteRangeMarkedSupIntegratedLipschitz D G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have H: Tendsto (fun v:ℝ=>(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a) (𝓝[≥] t)
      (𝓝 ((F.1 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a)):=(hR.sub tendsto_const_nhds).sub hG
  have he:∀v:ℝ,asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a=
      (F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a:=by
    intro v;unfold asepFiniteRangeMarkedEnvMartingale;dsimp only;rw [←hI]
  simpa only [he] using H

#print axioms asepFiniteRangeMarkedSupIntegratedLipschitz
#print axioms asepFiniteRangeMarkedEnvMartingaleRightContinuousAE
end
end ASEPTwoPin
