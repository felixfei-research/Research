import ASEPFiniteRangeMarkedCompensatedMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedPastRateExactAllAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastRate D p i t a v=asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a v.toNNReal):=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp] with a ha
  intro t v hv hvt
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

theorem asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
  filter_upwards [asepFiniteRangeMarkedPastRateExactAllAE D ρ hρ hρ1 p hp i] with a ha
  intro t
  unfold asepFiniteRangeMarkedAdaptedCumulativeRate asepFiniteRangeMarkedIntegratedRate
  apply intervalIntegral.integral_congr
  intro v hv
  have ht:0≤(t:ℝ):=t.2
  rw [uIcc_of_le ht] at hv
  rw [ha t v hv.1 hv.2]
  simp only [zero_add]

#print axioms asepFiniteRangeMarkedPastRateExactAllAE
#print axioms asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE
end
end ASEPTwoPin
