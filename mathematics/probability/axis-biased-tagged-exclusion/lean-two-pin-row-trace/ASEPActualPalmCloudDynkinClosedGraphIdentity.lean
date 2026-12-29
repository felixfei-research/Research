import ASEPActualPalmCloudCylinderDynkinIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCloudDynkinClosedGraphFixedAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (q:GlobalCloudL2×GlobalCloudL2)
    (hQ:Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n))) atTop (𝓝 q))
    (M:NNReal→ActualPalmMarkedRealTimePath→ℝ) (r:ℕ→ℕ) (hr:StrictMono r)
    (hM:∀t:NNReal,∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      Tendsto (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a) atTop (𝓝 (M t a))) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      M t a=actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t-actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0-
       actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=fun n=>actualPalmCylinderLp (V (r n)) (g (r n)) (hg (r n))
  let l:=fun n=>actualPalmCylinderGeneratorLp ρ p (V (r n)) (g (r n)) (hg (r n))
  have hf:Tendsto f atTop (𝓝 q.1):=(continuous_fst.tendsto q).comp (hQ.comp hr.tendsto_atTop)
  have hl:Tendsto l atTop (𝓝 q.2):=(continuous_snd.tendsto q).comp (hQ.comp hr.tendsto_atTop)
  let X:=fun n a=>actualPalmCloudEnvObs ρ hρ hρ1 (f n) a t
  let Y:=fun n a=>actualPalmCloudEnvObs ρ hρ hρ1 (f n) a 0
  let Z:=fun n a=>actualPalmCloudEnvAdditive ρ hρ hρ1 (l n) t a
  have hX:=actualPalmCloudEnvObsTendstoInMeasure ρ hρ hρ1 p hp hpos f q.1 hf t
  have hY:=actualPalmCloudEnvObsTendstoInMeasure ρ hρ hρ1 p hp hpos f q.1 hf 0
  have hZ:=actualPalmCloudEnvAdditiveTendstoInMeasure ρ hρ hρ1 p hp hpos l q.2 hl t
  obtain ⟨s,hs,hXs⟩:=hX.exists_seq_tendsto_ae
  obtain ⟨u,hu,hYu⟩:=(hY.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,hZv⟩:=((hZ.comp hs.tendsto_atTop).comp hu.tendsto_atTop).exists_seq_tendsto_ae
  have hI:∀ᵐa ∂μ,∀n:ℕ,actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a=X n a-Y n a-Z n a:=by
    rw [ae_all_iff]
    exact fun n=>actualPalmCloudCylinderDynkinFixedAE ρ hρ hρ1 p hp hpos (V (r n)) (g (r n)) (hg (r n)) t
  filter_upwards [hM t,hXs,hYu,hZv,hI] with a hMt hX hY hZ hI
  have hMt':Tendsto (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r (s (u (v n))))) (g (r (s (u (v n))))) t a) atTop (𝓝 (M t a)):=
    ((hMt.comp hs.tendsto_atTop).comp hu.tendsto_atTop).comp hv.tendsto_atTop
  have hX':Tendsto (fun n=>X (s (u (v n))) a) atTop (𝓝 (actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t)):=
    (hX.comp hu.tendsto_atTop).comp hv.tendsto_atTop
  have hY':Tendsto (fun n=>Y (s (u (v n))) a) atTop (𝓝 (actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0)):=
    hY.comp hv.tendsto_atTop
  have hZ':Tendsto (fun n=>Z (s (u (v n))) a) atTop (𝓝 (actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a)):=hZ
  apply tendsto_nhds_unique hMt'
  apply ((hX'.sub hY').sub hZ').congr'
  filter_upwards [] with n
  exact (hI (s (u (v n)))).symm

#print axioms actualPalmCloudDynkinClosedGraphFixedAE
end
end ASEPTwoPin
