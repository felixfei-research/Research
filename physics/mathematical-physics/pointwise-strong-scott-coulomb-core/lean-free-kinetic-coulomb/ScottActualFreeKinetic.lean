import ScottFiniteDimFourierUnitary
import ScottUnitaryKineticPullback

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))

def kineticWeight (k:Space d):ℝ := 4*Real.pi^2*‖k‖^2

theorem kinetic_weight_nonnegative (k:Space d):0≤kineticWeight k:=by unfold kineticWeight;positivity
theorem kinetic_weight_measurable : Measurable (kineticWeight (d:=d)):=by unfold kineticWeight;fun_prop

/-- Actual free Euclidean kinetic operator on arbitrary finite-dimensional
spin-valued L², via the proved full Fourier unitary. The domain is exactly
the Fourier H² domain (the multiplier |2πk|² belongs to L²). -/
def actualFreeKinetic : L→ₗ.[ℂ] L:=
  kineticPullback actualFourierUnitary (actualMultiplier volume kineticWeight)

set_option maxHeartbeats 1500000 in
theorem actual_free_kinetic_selfadjoint : IsSelfAdjoint (actualFreeKinetic (H:=H) (d:=d)):=by
  have hM:IsSelfAdjoint (actualMultiplier (H:=H) (volume:Measure (Space d)) kineticWeight):=
    actual_multiplier_selfadjoint _ _ kinetic_weight_nonnegative kinetic_weight_measurable
  exact kinetic_pullback_selfadjoint (actualFourierUnitary (d:=d) (H:=H)) _ hM
    (multiplier_nonnegative (H:=H) (volume:Measure (Space d)) kineticWeight kinetic_weight_nonnegative)

set_option maxHeartbeats 1500000 in
theorem actual_free_kinetic_nonnegative (u:(actualFreeKinetic (H:=H) (d:=d)).domain):
    0≤(⟪(u:L),actualFreeKinetic u⟫_ℂ).re:=
  kinetic_pullback_positive (actualFourierUnitary (d:=d) (H:=H)) _ (multiplier_nonnegative (H:=H) (volume:Measure (Space d)) kineticWeight kinetic_weight_nonnegative) u

theorem actual_free_kinetic_domain (u:L):
    u∈(actualFreeKinetic (H:=H) (d:=d)).domain ↔
    MemLp (fun k=>kineticWeight k • actualFourierUnitary u k) 2 volume := Iff.rfl

theorem actual_free_kinetic_fourier_graph (u:(actualFreeKinetic (H:=H) (d:=d)).domain):
    actualFourierUnitary (actualFreeKinetic u) =ᵐ[volume]
      (fun k=>kineticWeight k • actualFourierUnitary (u:L) k):=by
  have hm:MemLp (fun k=>kineticWeight k • actualFourierUnitary (u:L) k) 2 volume:=u.prop
  change actualFourierUnitary (actualFourierUnitary.symm (hm.toLp _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hm.coeFn_toLp

end
end ScottKinetic
#print axioms ScottKinetic.actual_free_kinetic_selfadjoint
#print axioms ScottKinetic.actual_free_kinetic_domain
#print axioms ScottKinetic.actual_free_kinetic_fourier_graph
