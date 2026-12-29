import ASEPFiniteRangeMarkedCompletedEnvRightContinuous
import ASEPActualPalmMarkedCompletedEnvCadlag
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedEnvMartingaleLeftLimitAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a) (𝓝[<] t) (𝓝 L):=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp,
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha hI
  intro t ht
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  obtain ⟨η,hη⟩:=(ha t).2
  have hR:Tendsto (fun v:ℝ=>(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) (𝓝[<] t)
      (𝓝 (actualCylinderEval ρ s V g η).re):=by
    have H:= (Complex.continuous_re.comp (actualPalmCylinderEvalContinuous ρ s V g)).continuousAt.tendsto.comp hη
    change Tendsto (fun v:ℝ=>(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)).re) (𝓝[<] t) (𝓝 (actualCylinderEval ρ s V g η).re) at H
    apply H.congr'
    filter_upwards [(eventually_gt_nhds ht).filter_mono (nhdsWithin_le_nhds (s:=Iio t))] with v hv
    rw [asepFiniteRangeMarkedEnvCylinderEval]
    congr 1;congr 1;funext x
    change actualPalmRightValue _ v x=actualPalmRightValue _ ((v.toNNReal:NNReal):ℝ) x
    rw [Real.coe_toNNReal _ hv.le]
  have hG:Tendsto (fun v:ℝ=>asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a) (𝓝[<] t)
      (𝓝 (asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a)):=
    (((asepFiniteRangeMarkedSupIntegratedLipschitz D G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨(actualCylinderEval ρ s V g η).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a,?_⟩
  have H: Tendsto (fun v:ℝ=>(F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a) (𝓝[<] t)
      (𝓝 ((actualCylinderEval ρ s V g η).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 t.toNNReal a)):=(hR.sub tendsto_const_nhds).sub hG
  have he:∀v:ℝ,asepFiniteRangeMarkedEnvMartingale D ρ p V g v.toNNReal a=
      (F.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
      asepFiniteRangeMarkedSupIntegrated D G 0 v.toNNReal a:=by
    intro v;unfold asepFiniteRangeMarkedEnvMartingale;dsimp only;rw [←hI]
  simpa only [he] using H

theorem asepFiniteRangeMarkedCompletedEnvCadlagAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a-
        asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a|≤ε):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  have H:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀n:ℕ,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) v.toNNReal a) (𝓝[<] t) (𝓝 L):=by
    rw [ae_all_iff];intro n
    exact asepFiniteRangeMarkedEnvMartingaleLeftLimitAE D ρ hρ hρ1 p hp hpos (V (r n)) (g (r n))
  filter_upwards [hA,H,asepFiniteRangeMarkedCompletedEnvRightContinuousAE D ρ hρ hρ1 p hp hpos V g r hA] with a ha hL hR
  exact ⟨hR,actualPalmUniformLimitLeftLimit _ _ ha hL⟩

#print axioms asepFiniteRangeMarkedEnvMartingaleLeftLimitAE
#print axioms asepFiniteRangeMarkedCompletedEnvCadlagAE
end
end ASEPTwoPin
