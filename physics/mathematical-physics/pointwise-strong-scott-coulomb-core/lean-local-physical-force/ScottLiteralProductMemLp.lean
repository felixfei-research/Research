import ScottActualLiteralCutoffProductGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {Y H:Type*}[MeasurableSpace Y] {μ:Measure Y} [SFinite μ]
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "F" => Lp H 2 μ
set_option maxHeartbeats 1000000

/-- Literal jointly measurable field with L² Bochner slice representative
is a genuine product L² field (Tonelli/Fubini); no independent product
integrability assumption is required for the physical Coulomb term. -/
theorem actual_literal_product_memLp (f:Y×Space 3→H)(hf:AEStronglyMeasurable f (μ.prod volume))
    (W:Space 3→F)(hW:MemLp W 2 volume)
    (he:∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂μ,W x y=f (y,x)):
    MemLp f 2 (μ.prod volume):=by
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  apply (integrable_prod_iff' (hf.norm.pow 2)).mpr
  constructor
  · filter_upwards [he] with x hx
    have hq:Integrable (fun y=>‖W x y‖^2) μ:=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (W x)).1).mp (Lp.memLp (W x))
    exact hq.congr (hx.mono (fun y hy=>congrArg (fun a:H=>‖a‖^2) hy))
  · have hI:Integrable (fun x=>‖W x‖^2) (volume:Measure (Space 3)):=
      (memLp_two_iff_integrable_sq_norm hW.1).mp hW
    apply hI.congr
    filter_upwards [he] with x hx
    have hq:(∫ y,‖W x y‖^2 ∂μ)=‖W x‖^2:=by
      rw [←ScottFourier.real_l2_norm_sq_physical (W x) (Lp.memLp (W x)),Lp.toLp_coeFn]
    rw [←hq]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [hy]
    change ‖f (y,x)‖^2=‖‖f (y,x)‖^2‖
    rw [Real.norm_of_nonneg (sq_nonneg _)]

end
end ScottKinetic
#print axioms ScottKinetic.actual_literal_product_memLp
