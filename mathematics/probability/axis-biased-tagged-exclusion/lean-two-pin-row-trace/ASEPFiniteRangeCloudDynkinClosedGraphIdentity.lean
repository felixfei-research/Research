import ASEPFiniteRangeCloudCylinderDynkinIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCloudDynkinClosedGraphFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (q:GlobalCloudL2×GlobalCloudL2)
    (hQ:Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n))) atTop (𝓝 q))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (r:ℕ→ℕ) (hr:StrictMono r)
    (hM:∀t:NNReal,∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      Tendsto (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a) atTop (𝓝 (M t a))) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      M t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t-asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0-
       asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let f:=fun n=>actualPalmCylinderLp (V (r n)) (g (r n)) (hg (r n))
  let l:=fun n=>asepFiniteRangeCylinderGeneratorLp ρ D p (V (r n)) (g (r n)) (hg (r n))
  have hf:Tendsto f atTop (𝓝 q.1):=(continuous_fst.tendsto q).comp (hQ.comp hr.tendsto_atTop)
  have hl:Tendsto l atTop (𝓝 q.2):=(continuous_snd.tendsto q).comp (hQ.comp hr.tendsto_atTop)
  let X:=fun n a=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (f n) a t
  let Y:=fun n a=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (f n) a 0
  let Z:=fun n a=>asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (l n) t a
  have hX:=asepFiniteRangeCloudEnvObsTendstoInMeasure D hD ρ hρ hρ1 p hp hpos f q.1 hf t
  have hY:=asepFiniteRangeCloudEnvObsTendstoInMeasure D hD ρ hρ hρ1 p hp hpos f q.1 hf 0
  have hZ:=asepFiniteRangeCloudEnvAdditiveTendstoInMeasure D hD ρ hρ hρ1 p hp hpos l q.2 hl t
  obtain ⟨s,hs,hXs⟩:=hX.exists_seq_tendsto_ae
  obtain ⟨u,hu,hYu⟩:=(hY.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,hZv⟩:=((hZ.comp hs.tendsto_atTop).comp hu.tendsto_atTop).exists_seq_tendsto_ae
  have hI:∀ᵐa ∂μ,∀n:ℕ,asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a=X n a-Y n a-Z n a:=by
    rw [ae_all_iff]
    exact fun n=>asepFiniteRangeCloudCylinderDynkinFixedAE D hD ρ hρ hρ1 p hp hpos (V (r n)) (g (r n)) (hg (r n)) t
  filter_upwards [hM t,hXs,hYu,hZv,hI] with a hMt hX hY hZ hI
  have hMt':Tendsto (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r (s (u (v n))))) (g (r (s (u (v n))))) t a) atTop (𝓝 (M t a)):=
    ((hMt.comp hs.tendsto_atTop).comp hu.tendsto_atTop).comp hv.tendsto_atTop
  have hX':Tendsto (fun n=>X (s (u (v n))) a) atTop (𝓝 (asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t)):=
    (hX.comp hu.tendsto_atTop).comp hv.tendsto_atTop
  have hY':Tendsto (fun n=>Y (s (u (v n))) a) atTop (𝓝 (asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0)):=
    hY.comp hv.tendsto_atTop
  have hZ':Tendsto (fun n=>Z (s (u (v n))) a) atTop (𝓝 (asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a)):=hZ
  apply tendsto_nhds_unique hMt'
  apply ((hX'.sub hY').sub hZ').congr'
  filter_upwards [] with n
  exact (hI (s (u (v n)))).symm

#print axioms asepFiniteRangeCloudDynkinClosedGraphFixedAE
end
end ASEPTwoPin
