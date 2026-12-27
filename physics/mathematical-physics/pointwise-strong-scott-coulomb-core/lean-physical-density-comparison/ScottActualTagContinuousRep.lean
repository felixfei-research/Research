import ScottActualDensitySpinSum
import ScottTagGrowingCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap FourierTransform
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1200000

/-- Genuine spectral amplitude of the full H² tag graph is L¹ by
the three-dimensional weighted Fourier bound, without assuming L¹
of the physical uncut tag. -/
theorem actual_tag_fourier_integrable (u:(B).domain):
    Integrable (actualFourierUnitary (H:=H) (d:=3) (u:L)):=by
  let F:=actualFourierUnitary (H:=H) (d:=3) (u:L)
  let T:=actualFourierUnitary (H:=H) (d:=3) (B u)
  have hW:MemLp (ScottActual.lapAmp (F:Space 3→H)) 2 volume:=by
    have hK:(fun k:Space 3=> (4*Real.pi^2)⁻¹*‖T k‖)=ᵐ[volume] ScottActual.lapAmp F:=by
      filter_upwards [actual_free_kinetic_fourier_graph u] with k hk
      change T k=kineticWeight k • F k at hk
      rw [hk,norm_smul,Real.norm_of_nonneg (kinetic_weight_nonnegative k)]
      unfold kineticWeight ScottActual.lapAmp
      field_simp [Real.pi_ne_zero]
    exact ((Lp.memLp T).norm.const_mul ((4*Real.pi^2)⁻¹)).ae_eq hK
  exact ScottActual.amp_integrable F (Lp.memLp F).1
    (ScottActual.weighted_from_two_memLp F (Lp.memLp F) hW)

def actualTagContinuousRep (u:(B).domain):Space 3→H:=
  𝓕⁻ (actualFourierUnitary (H:=H) (d:=3) (u:L))

/-- Actual physical uncut H² tag admits a canonical continuous
representative, equal almost everywhere to the operator-domain L²
vector. -/
theorem actual_tag_continuous_rep (u:(B).domain):
    Continuous (actualTagContinuousRep u) ∧
      (u:L)=ᵐ[volume] actualTagContinuousRep u:=by
  let F:=actualFourierUnitary (H:=H) (d:=3) (u:L)
  have hF:Integrable F:=actual_tag_fourier_integrable u
  have hL:=Lp.memLp F
  refine ⟨inverse_continuous F hF,?_⟩
  have he:=unitary_inverse_integrable (F:Space 3→H) hF hL
  rw [Lp.toLp_coeFn F hL] at he
  change actualFourierUnitary.symm (actualFourierUnitary (u:L))=_ at he
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  change (u:L)=ᵐ[volume] 𝓕⁻ (F:Space 3→H)
  rw [he]
  exact MemLp.coeFn_toLp _

end
end ScottKinetic
#print axioms ScottKinetic.actual_tag_fourier_integrable
#print axioms ScottKinetic.actual_tag_continuous_rep
