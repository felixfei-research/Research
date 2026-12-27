import ScottActualProjectedBochnerEquation
import ScottActualCurriedRepulsionPositive
import ScottActualTagGraphApprox

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {X H:Type*}[MeasurableSpace X]{μ:Measure X}
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 μ

/-- Consequence of the exact Bochner L² equality for representatives. -/
theorem four_field_equation_ae (T A V W:L)(he:T+A+V+W=0):
    ∀ᵐ x ∂μ,T x+A x+V x+W x=0:=by
  have h0:∀ᵐ x ∂μ,(T+A+V+W) x=0:=by
    rw [he]
    exact Lp.coeFn_zero H 2 μ
  filter_upwards [h0,Lp.coeFn_add (T+A+V) W,Lp.coeFn_add (T+A) V,Lp.coeFn_add T A] with x h0 h1 h2 h3
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.add_apply] at h0
  exact h0

theorem graph_pair_nonnegative_ae (C:H→ₗ.[ℂ] H)
    (hpos:∀ w:C.domain,0≤(⟪(w:H),C w⟫_ℂ).re)
    (U V:X→H)(hg:∀ᵐ x ∂μ,(U x,V x)∈C.graph):
    ∀ᵐ x ∂μ,0≤(⟪U x,V x⟫_ℂ).re:=by
  filter_upwards [hg] with x h
  obtain ⟨v,hv,hCv⟩:=C.mem_graph_iff.mp h
  change (v:H)=U x at hv
  change C v=V x at hCv
  rw [←hv,←hCv]
  exact hpos v

end
end ScottKinetic
#print axioms ScottKinetic.four_field_equation_ae
#print axioms ScottKinetic.graph_pair_nonnegative_ae
