import LuRowlettActualNearMassLimit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential

noncomputable def positiveRadiusFilter : Filter {r:ℝ // 0<r} := (𝓝[>] (0:ℝ)).comap Subtype.val

set_option maxHeartbeats 1000000 in
theorem actualNearLpConvergence (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0)
    (p:ℝ) (hp:1≤p) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>expErrorPower p (signedKernelPotential (nearSigned r.1 r.2 μ) w)) annulus volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in annulus,expErrorPower p
      (signedKernelPotential (nearSigned r.1 r.2 μ) w))
      positiveRadiusFilter (𝓝 0) :=
  signedNearFieldLpConvergence (l:=positiveRadiusFilter) (fun r:{r:ℝ // 0<r}=>nearSigned r.1 r.2 μ)
    (fun r=>nearSignedSupport r.1 r.2 μ) (actualNearMassTendsto μ h0) p hp

#print axioms actualNearLpConvergence
end LuRowlettLogPotential
