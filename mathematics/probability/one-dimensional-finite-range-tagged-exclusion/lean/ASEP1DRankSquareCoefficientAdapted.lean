import ASEP1DRankAdaptedProcess
import ASEP1DRankSquareCoefficientHistoryError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem rankSquareCoefficientPastSup_exactAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastSup (embeddedSupport S) (rankSquareCoefficientObservable S p hp) t a v=
      actualRankSquareCoefficientAt S p a v.toNNReal:=by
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
  rw [rankSquareCoefficientObservable_apply,Complex.ofReal_re]
  exact (rankSquareCoefficient_support S p _ _ hn).symm
def actualRankSquareCoefficientAdapted (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  asepFiniteRangeMarkedAdaptedSupIntegral (embeddedSupport S) (rankSquareCoefficientObservable S p hp) t a
theorem actualRankSquareCoefficientAdapted_measurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (actualRankSquareCoefficientAdapted S p hp t):=
  asepFiniteRangeMarkedAdaptedSupIntegralMeasurable _ _ _
theorem actualRankSquareCoefficientAdapted_exactAllAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualRankSquareCoefficientAdapted S p hp t a=actualRankSquareCoefficientIntegral S p a 0 t:=by
  filter_upwards [rankSquareCoefficientPastSup_exactAE S ρ hρ hρ1 p hp] with a ha
  intro t
  unfold actualRankSquareCoefficientAdapted asepFiniteRangeMarkedAdaptedSupIntegral actualRankSquareCoefficientIntegral
  change (∫v in 0..(t:ℝ),asepFiniteRangeMarkedPastSup _ _ t a v)=∫v in 0..(t:ℝ),actualRankSquareCoefficientAt S p a v.toNNReal
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hv
  exact ha t v hv.1 hv.2
#print axioms rankSquareCoefficientPastSup_exactAE
#print axioms actualRankSquareCoefficientAdapted_measurable
#print axioms actualRankSquareCoefficientAdapted_exactAllAE
end
end ASEP1D
