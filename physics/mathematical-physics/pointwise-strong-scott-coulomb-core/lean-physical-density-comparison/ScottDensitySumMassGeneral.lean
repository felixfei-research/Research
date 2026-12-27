import ScottActualScaledGroundDensityCell

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H][CompleteSpace H]
variable {ι:Type*}[Fintype ι]
local notation "X" => Space 3
set_option maxHeartbeats 500000

theorem density_sum_mass_ae (d:X→ℝ)(U:ι→Lp H 2 (volume:Measure X))(c:ℝ)
    (h:d=ᵐ[volume] fun x=>c*∑ t,‖U t x‖^2):
    (∫ x in ball (0:X) 4,d x)=c*∑ t,ScottFourier.tagLocalMass (U t):=by
  have hi(t:ι):Integrable (fun x:X=>‖U t x‖^2):=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (U t)).1).mp (Lp.memLp (U t))
  have he:(∫ x in ball (0:X) 4,d x)=(∫ x in ball (0:X) 4,c*∑ t,‖U t x‖^2):=
    integral_congr_ae (h.filter_mono (ae_mono Measure.restrict_le_self))
  rw [he,integral_const_mul,integral_finset_sum _ (fun t _=>(hi t).integrableOn)]
  rfl

end
end ScottKinetic
#print axioms ScottKinetic.density_sum_mass_ae
