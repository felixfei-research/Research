import RobinTightGraphCompact
import RobinLocalizedTailMass
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1800000
variable {dim : ℕ}
theorem truncated_mass_distance_sq (D:Region dim) (c:Point dim) {R:ℝ} (hc:c∈D.carrier) (hR:0<R) (u:H1 D) :
    dist (globalH1Mass D u) (truncatedH1Mass D c hc hR u)^2 =
    ∫ z in (ball c R)ᶜ,(H1Mass D u z)^2 ∂BulkMeasure D.carrier := by
  let F:=globalH1Mass D u
  let G:=truncatedH1Mass D c hc hR u
  change dist F G ^2=_
  rw [dist_eq_norm,←Lp.toLp_coeFn (F-G) (Lp.memLp (F-G)),real_memLp_norm_sq_integral]
  have H:=ball_restrict_zero_ae D c R hc hR u
  change (G:Point dim→ℝ)=ᵐ[volume] (ball c R).indicator F at H
  have hAE:∀ᵐ z ∂(volume:Measure (Point dim)),((F-G) z)^2=
      D.carrier.indicator ((ball c R)ᶜ.indicator (fun z=>(H1Mass D u z)^2)) z := by
    filter_upwards [Lp.coeFn_sub F G,H,zero_extend_ae D (H1Mass D u)] with z h1 h2 h3
    change F z=D.carrier.indicator (H1Mass D u) z at h3
    rw [h1,Pi.sub_apply,h2]
    by_cases hD:z∈D.carrier <;> by_cases hB:z∈ball c R <;> simp [hD,hB,h3]
  rw [integral_congr_ae hAE,integral_indicator D.open_carrier.measurableSet,integral_indicator isOpen_ball.measurableSet.compl]
#print axioms truncated_mass_distance_sq
end RobinFull
