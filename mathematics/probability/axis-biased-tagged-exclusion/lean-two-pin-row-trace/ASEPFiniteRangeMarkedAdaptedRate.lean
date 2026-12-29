import ASEPFiniteRangeMarkedPastMeshRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedPastRate (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ):ℝ:=
  limsup (fun n:ℕ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v))) atTop

theorem asepFiniteRangeMarkedPastRateMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal):
    @Measurable ((ASEPFiniteRangeMarkedRealTimePath D)×ℝ) ℝ
      ((asepFiniteRangeMarkedNaturalPast D t).prod (inferInstance:MeasurableSpace ℝ)) _
      (Function.uncurry (asepFiniteRangeMarkedPastRate D p i t)):=by
  exact Measurable.limsup (fun n=>asepFiniteRangeMarkedPastMeshRateMeasurable D p i t n)

theorem asepFiniteRangeMarkedPastRateExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastRate D p i t a v=asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a v.toNNReal):=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp] with a ha
  intro v hv hvt
  let x:=squeezeSite (i.val)
  have H: Tendsto (fun n:ℕ=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x)
      atTop (𝓝 (actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)) :=
    (tendsto_pi_nhds.mp (ha v).1 x).comp (asepFiniteRangeMarkedPastMeshTimeTendsto D t v hv hvt)
  rw [nhds_discrete,tendsto_pure] at H
  have HE:∀ᶠn:ℕ in atTop,
      (asepFiniteRangeMarkedEnvRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v)) x=
      (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal) x:=by
    filter_upwards [H] with n hn
    change actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x=
      actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  have HT:Tendsto (fun n:ℕ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v))) atTop
      (𝓝 (asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a v.toNNReal))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [HE] with n hn
    simp only [asepFiniteRangeMarkedRate,asepFiniteRangeMarkedJointRegularization,asepFiniteRangeArrowGate,Prod.fst,Prod.snd]
    change (if Bool.not (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal x)=true then p i else 0)=
      (if Bool.not (asepFiniteRangeMarkedEnvRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v) x)=true then p i else 0)
    rw [hn]
  exact HT.limsup_eq

def asepFiniteRangeMarkedAdaptedCumulativeRate (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(t:ℝ),asepFiniteRangeMarkedPastRate D p i t a v

theorem asepFiniteRangeMarkedAdaptedCumulativeRateMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedAdaptedCumulativeRate D p i t):=by
  letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
  have hd:0≤(t:ℝ):=t.2
  unfold asepFiniteRangeMarkedAdaptedCumulativeRate
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (t:ℝ))) (asepFiniteRangeMarkedPastRateMeasurable D p i t).stronglyMeasurable

theorem asepFiniteRangeMarkedAdaptedCumulativeRateExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    asepFiniteRangeMarkedAdaptedCumulativeRate D p i t=ᶠ[ae (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)] asepFiniteRangeMarkedIntegratedRate D p i 0 t:=by
  filter_upwards [asepFiniteRangeMarkedPastRateExactAE D ρ hρ hρ1 p hp i t] with a ha
  unfold asepFiniteRangeMarkedAdaptedCumulativeRate asepFiniteRangeMarkedIntegratedRate
  apply intervalIntegral.integral_congr
  intro v hv
  have ht:0≤(t:ℝ):=t.2
  rw [uIcc_of_le ht] at hv
  rw [ha v hv.1 hv.2]
  simp only [zero_add]

#print axioms asepFiniteRangeMarkedPastRateMeasurable
#print axioms asepFiniteRangeMarkedPastRateExactAE
#print axioms asepFiniteRangeMarkedAdaptedCumulativeRateMeasurable
#print axioms asepFiniteRangeMarkedAdaptedCumulativeRateExactAE
end
end ASEPTwoPin
