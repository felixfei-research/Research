import ASEPActualPalmMarkedCountableMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmCylinderEvalContinuous (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    Continuous (actualCylinderEval ρ s V g):=by
  unfold actualCylinderEval
  apply continuous_finset_sum
  intro B _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro x _
  exact (continuous_of_discreteTopology (f:=fun b:Bool=>(actualBulkCentered ρ s b:ℂ))).comp (continuous_apply x)

theorem actualPalmMarkedSupIntegratedLipschitz (G:actualPalmMarkedSupClosure) (a:ActualPalmMarkedRealTimePath):
    LipschitzWith ⟨‖G‖,norm_nonneg _⟩ (fun t:NNReal=>actualPalmMarkedSupIntegrated G 0 t a):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hB:∀u v:NNReal,u≤v→dist (actualPalmMarkedSupIntegrated G 0 u a) (actualPalmMarkedSupIntegrated G 0 v a)≤‖G‖*dist u v:=by
    intro u v huv
    have H:=actualPalmMarkedSupIntegratedAdd G u (v-u) a
    rw [add_tsub_cancel_of_le huv] at H
    rw [Real.dist_eq,show actualPalmMarkedSupIntegrated G 0 u a-actualPalmMarkedSupIntegrated G 0 v a= -actualPalmMarkedSupIntegrated G u (v-u) a by linarith,abs_neg]
    have he:dist u v=((v:ℝ)-(u:ℝ)):=by
      change |(u:ℝ)-(v:ℝ)|=_
      rw [abs_of_nonpos (by exact sub_nonpos.mpr (show (u:ℝ)≤(v:ℝ) from huv))];ring
    rw [he,←NNReal.coe_sub huv,mul_comm]
    exact actualPalmMarkedSupIntegratedBound G u (v-u) a
  rcases le_total s t with h|h
  · exact hB s t h
  · rw [dist_comm s t,dist_comm (actualPalmMarkedSupIntegrated G 0 s a) (actualPalmMarkedSupIntegrated G 0 t a)]
    exact hB t s h

theorem actualPalmMarkedEnvMartingaleRightContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmMarkedEnvMartingale ρ p V g t.toNNReal a)):=by
  filter_upwards [actualPalmMarkedEnvRegularizationAERealCadlag ρ hρ hρ1 p hp hpos,
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha hI
  intro t ht
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  have hR: Tendsto (fun v:ℝ=>(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) (𝓝[≥] t)
      (𝓝 (F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re):=by
    have H:= (Complex.continuous_re.comp (actualPalmCylinderEvalContinuous ρ s V g)).continuousAt.tendsto.comp (ha t).1
    change Tendsto (fun v:ℝ=>(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x)).re) (𝓝[≥] t)
      (𝓝 (actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) t x)).re) at H
    rw [show (F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re=(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) t x)).re by
      rw [actualPalmMarkedEnvCylinderEval];change _=_
      congr 1;congr 1;funext x;change actualPalmRightValue _ ((t.toNNReal:NNReal):ℝ) x=_
      rw [Real.coe_toNNReal _ ht]]
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0:0≤v:=ht.trans hv
    rw [actualPalmMarkedEnvCylinderEval]
    congr 1;congr 1;funext x
    change actualPalmRightValue _ v x=actualPalmRightValue _ ((v.toNNReal:NNReal):ℝ) x
    rw [Real.coe_toNNReal _ hv0]
  have hG: Tendsto (fun v:ℝ=>actualPalmMarkedSupIntegrated G 0 v.toNNReal a) (𝓝[≥] t)
      (𝓝 (actualPalmMarkedSupIntegrated G 0 t.toNNReal a)):=
    (((actualPalmMarkedSupIntegratedLipschitz G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have H: Tendsto (fun v:ℝ=>(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 v.toNNReal a) (𝓝[≥] t)
      (𝓝 ((F.1 (actualPalmMarkedJointRegularization a t.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 t.toNNReal a)):=(hR.sub tendsto_const_nhds).sub hG
  have he:∀v:ℝ,actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a=
      (F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 v.toNNReal a:=by
    intro v;unfold actualPalmMarkedEnvMartingale;dsimp only;rw [←hI]
  simpa only [he] using H

#print axioms actualPalmCylinderEvalContinuous
#print axioms actualPalmMarkedSupIntegratedLipschitz
#print axioms actualPalmMarkedEnvMartingaleRightContinuousAE
end
end ASEPTwoPin
