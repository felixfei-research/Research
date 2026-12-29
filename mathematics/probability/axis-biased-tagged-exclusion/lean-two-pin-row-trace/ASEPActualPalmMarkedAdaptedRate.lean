import ASEPActualPalmMarkedPastMeshRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedPastRate (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal) (a:ActualPalmMarkedRealTimePath) (v:ℝ):ℝ:=
  limsup (fun n:ℕ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime t n v))) atTop

theorem actualPalmMarkedPastRateMeasurable (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal):
    @Measurable (ActualPalmMarkedRealTimePath×ℝ) ℝ
      ((actualPalmMarkedNaturalPast t).prod (inferInstance:MeasurableSpace ℝ)) _
      (Function.uncurry (actualPalmMarkedPastRate p i t)):=by
  exact Measurable.limsup (fun n=>actualPalmMarkedPastMeshRateMeasurable p i t n)

theorem actualPalmMarkedPastRateExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀v:ℝ,0≤v→v≤t→
      actualPalmMarkedPastRate p i t a v=actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a v.toNNReal):=by
  filter_upwards [actualPalmMarkedEnvRegularizationAERealCadlag ρ hρ hρ1 p hp hpos] with a ha
  intro v hv hvt
  let x:=squeezeSite (actualPalmDirection (actualNearestTagKind i))
  have H: Tendsto (fun n:ℕ=>actualPalmRightValue (actualPalmMarkedClampedEnv a) (actualPalmMarkedPastMeshTime t n v:ℝ) x)
      atTop (𝓝 (actualPalmRightValue (actualPalmMarkedClampedEnv a) v x)) :=
    (tendsto_pi_nhds.mp (ha v).1 x).comp (actualPalmMarkedPastMeshTimeTendsto t v hv hvt)
  rw [nhds_discrete,tendsto_pure] at H
  have HE:∀ᶠn:ℕ in atTop,
      (actualPalmMarkedEnvRegularization a (actualPalmMarkedPastMeshTime t n v)) x=
      (actualPalmMarkedEnvRegularization a v.toNNReal) x:=by
    filter_upwards [H] with n hn
    change actualPalmRightValue (actualPalmMarkedClampedEnv a) (actualPalmMarkedPastMeshTime t n v:ℝ) x=
      actualPalmRightValue (actualPalmMarkedClampedEnv a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  have HT:Tendsto (fun n:ℕ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime t n v))) atTop
      (𝓝 (actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a v.toNNReal))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [HE] with n hn
    simp only [actualPalmMarkedRate,actualPalmMarkedJointRegularization,actualPalmArrowGate,actualPalmTagGate,Prod.fst,Prod.snd]
    change (if Bool.not (actualPalmMarkedEnvRegularization a v.toNNReal x)=true then p i else 0)=
      (if Bool.not (actualPalmMarkedEnvRegularization a (actualPalmMarkedPastMeshTime t n v) x)=true then p i else 0)
    rw [hn]
  exact HT.limsup_eq

def actualPalmMarkedAdaptedCumulativeRate (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∫v in 0..(t:ℝ),actualPalmMarkedPastRate p i t a v

theorem actualPalmMarkedAdaptedCumulativeRateMeasurable (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedAdaptedCumulativeRate p i t):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  have hd:0≤(t:ℝ):=t.2
  unfold actualPalmMarkedAdaptedCumulativeRate
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (t:ℝ))) (actualPalmMarkedPastRateMeasurable p i t).stronglyMeasurable

theorem actualPalmMarkedAdaptedCumulativeRateExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    actualPalmMarkedAdaptedCumulativeRate p i t=ᶠ[ae (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)] actualPalmMarkedIntegratedRate p i 0 t:=by
  filter_upwards [actualPalmMarkedPastRateExactAE ρ hρ hρ1 p hp hpos i t] with a ha
  unfold actualPalmMarkedAdaptedCumulativeRate actualPalmMarkedIntegratedRate
  apply intervalIntegral.integral_congr
  intro v hv
  have ht:0≤(t:ℝ):=t.2
  rw [uIcc_of_le ht] at hv
  rw [ha v hv.1 hv.2]
  simp only [zero_add]

#print axioms actualPalmMarkedPastRateMeasurable
#print axioms actualPalmMarkedPastRateExactAE
#print axioms actualPalmMarkedAdaptedCumulativeRateMeasurable
#print axioms actualPalmMarkedAdaptedCumulativeRateExactAE
end
end ASEPTwoPin
