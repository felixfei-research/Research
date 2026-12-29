import ASEPFiniteRangeMarkedEnvIntervalReversal
import ASEPActualPalmIntervalObservableIntegral
import ASEPFiniteRangeMarkedStationaryCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem asepFiniteRangeActualIntervalObservableExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀v:ℝ,0≤v→v≤r→
      actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvIntervalPath D r a) v=asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal:=by
  dsimp only
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp] with a ha
  intro v hv hvr
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have HE:∀ᶠn:ℕ in atTop,∀x∈V,
      (asepFiniteRangeMarkedEnvRegularization D a (actualPalmMarkedPastMeshTime r n v)) x=
      (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal) x:=by
    rw [Finset.eventually_all]
    intro x hx
    have H: Tendsto (fun n:ℕ=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (actualPalmMarkedPastMeshTime r n v:ℝ) x)
      atTop (𝓝 (actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)) :=
      (tendsto_pi_nhds.mp (ha v).1 x).comp (actualPalmMarkedPastMeshTimeTendsto r v hv hvr)
    rw [nhds_discrete,tendsto_pure] at H
    filter_upwards [H] with n hn
    change actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (actualPalmMarkedPastMeshTime r n v:ℝ) x=
      actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  have HT:Tendsto (fun n:ℕ=>actualPalmIntervalMeshObservable F r n (asepFiniteRangeMarkedEnvIntervalPath D r a) v) atTop
      (𝓝 (asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [HE] with n hn
    change (F.1 (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal)).re =
      (F.1 (asepFiniteRangeMarkedEnvRegularization D a (actualPalmMarkedPastMeshTime r n v))).re
    exact congrArg Complex.re ((actualPalmCylinderEvalObservableSupport ρ (Real.sqrt (ρ*(1-ρ))) V g) _ _ (fun x hx=>(hn x hx).symm))
  exact HT.limsup_eq

#print axioms asepFiniteRangeActualIntervalObservableExactAE
end
end ASEPTwoPin
