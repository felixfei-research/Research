import ASEP1DRankAdaptedProcess
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem rankDriftPastSup_exactAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastSup (embeddedSupport S) (rankDriftObservable S p hp) t a v=
      actualRankDriftAt S p a v.toNNReal:=by
  unfold pathLaw
  let D:=embeddedSupport S
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha
  intro t v hv hvt
  have HE:∀ᶠn:ℕ in atTop,∀x∈rankDriftSupport S,
      (asepFiniteRangeMarkedEnvRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v)) x=
      (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal) x:=by
    rw [Finset.eventually_all]
    intro x hx
    have H:Tendsto (fun n:ℕ=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x)
        atTop (𝓝 (actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)):=
      (tendsto_pi_nhds.mp (ha v).1 x).comp (asepFiniteRangeMarkedPastMeshTimeTendsto D t v hv hvt)
    rw [nhds_discrete,tendsto_pure] at H
    filter_upwards [H] with n hn
    change actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x=
      actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  unfold asepFiniteRangeMarkedPastSup
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [HE] with n hn
  rw [rankDriftObservable_apply,Complex.ofReal_re]
  exact (rankDrift_support S p _ _ hn).symm
def actualRankDriftAdapted (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  asepFiniteRangeMarkedAdaptedSupIntegral (embeddedSupport S) (rankDriftObservable S p hp) t a
theorem actualRankDriftAdapted_measurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (actualRankDriftAdapted S p hp t):=
  asepFiniteRangeMarkedAdaptedSupIntegralMeasurable _ _ _
theorem actualRankDriftAdapted_exactAllAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualRankDriftAdapted S p hp t a=actualRankDriftIntegral S p a 0 t:=by
  filter_upwards [rankDriftPastSup_exactAE S ρ hρ hρ1 p hp] with a ha
  intro t
  unfold actualRankDriftAdapted asepFiniteRangeMarkedAdaptedSupIntegral actualRankDriftIntegral
  change (∫v in 0..(t:ℝ),asepFiniteRangeMarkedPastSup _ _ t a v)=∫v in 0..(t:ℝ),actualRankDriftAt S p a v.toNNReal
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hv
  exact ha t v hv.1 hv.2
#print axioms rankDriftPastSup_exactAE
#print axioms actualRankDriftAdapted_measurable
#print axioms actualRankDriftAdapted_exactAllAE
end
end ASEP1D
