import ScottActualCutoffProductLimit

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {X H:Type*}[MeasurableSpace X]{μ:Measure X}
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L₀" => Lp H 2 μ
set_option maxHeartbeats 1200000

/-- A strong L² convergence of class representatives is exactly
squared-norm convergence of their literal almost-everywhere fields. -/
theorem literal_l2_approx_of_strong (u:L₀)(v:ℕ→L₀)(f:ℕ→X→H)
    (hf:∀ n,v n=ᵐ[μ] f n)(hv:Tendsto v atTop (𝓝 u)):
    (∀ n,MemLp (f n) 2 μ) ∧
    Tendsto (fun n=>∫ x,‖f n x-u x‖^2 ∂μ) atTop (𝓝 0):=by
  have hm (n:ℕ):MemLp (f n) 2 μ:=(Lp.memLp (v n)).ae_eq (hf n)
  refine ⟨hm,?_⟩
  have hh:=((tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2)
  rw [show (0:ℝ)^2=0 by norm_num] at hh
  refine hh.congr ?_
  intro n
  let hU:=Lp.memLp u
  have he:(hm n).toLp (f n)=v n:=by
    apply Lp.ext
    exact (hm n).coeFn_toLp.trans (hf n).symm
  rw [←he,←Lp.toLp_coeFn u hU,←MemLp.toLp_sub,ScottFourier.real_l2_norm_sq_physical,Lp.toLp_coeFn]
  rfl

end
end ScottKinetic
#print axioms ScottKinetic.literal_l2_approx_of_strong
