import ASEPActualPalmTaggedCorrectorGridNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudEnvObsTendstoInMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:ℕ→GlobalCloudL2) (g:GlobalCloudL2) (hf:Tendsto f atTop (𝓝 g)) (t:NNReal):
    TendstoInMeasure (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      (fun n a=>actualPalmCloudEnvObs ρ hρ hρ1 (f n) a t) atTop (fun a=>actualPalmCloudEnvObs ρ hρ hρ1 g a t):=by
  let A:=fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a t
  let R:=actualPalmCloudBernoulliRealLp ρ hρ hρ1
  let P:=Lp.compMeasurePreservingₗᵢ (p:=2) (E:=ℝ) ℝ A (actualPalmMarkedEnvStationaryMeasurePreserving ρ hρ hρ1 p hp hpos t)
  have H:Tendsto (fun n=>P (R (f n))) atTop (𝓝 (P (R g))):=P.continuous.continuousAt.tendsto.comp
    ((actualPalmCloudBernoulliRealLpContinuous ρ hρ hρ1).continuousAt.tendsto.comp hf)
  apply (tendstoInMeasure_of_tendsto_Lp H).congr
  · intro n
    exact Lp.coeFn_compMeasurePreserving (R (f n)) (actualPalmMarkedEnvStationaryMeasurePreserving ρ hρ hρ1 p hp hpos t)
  · exact Lp.coeFn_compMeasurePreserving (R g) (actualPalmMarkedEnvStationaryMeasurePreserving ρ hρ hρ1 p hp hpos t)

theorem actualPalmCloudEnvAdditiveTendstoInMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:ℕ→GlobalCloudL2) (g:GlobalCloudL2) (hf:Tendsto f atTop (𝓝 g)) (t:NNReal):
    TendstoInMeasure (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      (fun n=>actualPalmCloudEnvAdditive ρ hρ hρ1 (f n) t) atTop (actualPalmCloudEnvAdditive ρ hρ hρ1 g t):=by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let A:=fun (v:GlobalCloudL2)=>actualPalmCloudEnvAdditive ρ hρ hρ1 v t
  have H (n:ℕ):μ {a|ε≤‖A (f n) a-A g a‖}≤ENNReal.ofReal ((t:ℝ)*‖f n-g‖/(ε/2)):=by
    apply le_trans (b:=μ {a|∃v:NNReal,v≤t∧ε/2 < |actualPalmCloudEnvAdditive ρ hρ hρ1 (f n-g) v a| })
    · apply measure_mono_ae
      filter_upwards [actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos (f n) g] with a ha h
      refine ⟨t,le_rfl,?_⟩
      rw [ha t]
      change ε≤‖A (f n) a-A g a‖ at h
      rw [Real.norm_eq_abs] at h
      change ε/2 < |A (f n) a-A g a|
      linarith
    · exact actualPalmCloudEnvAdditiveCrudeMaximal ρ hρ hρ1 p hp hpos (f n-g) t (ε/2) (by positivity)
  have h0:Tendsto (fun n=>‖f n-g‖) atTop (𝓝 0):=by simpa using (hf.sub (tendsto_const_nhds (x:=g))).norm
  have hL:Tendsto (fun n=>ENNReal.ofReal ((t:ℝ)*‖f n-g‖/(ε/2))) atTop (𝓝 0):=by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h0.const_mul (t:ℝ)).div_const (ε/2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _=>zero_le _) (Eventually.of_forall H)

#print axioms actualPalmCloudEnvObsTendstoInMeasure
#print axioms actualPalmCloudEnvAdditiveTendstoInMeasure
end
end ASEPTwoPin
