import ScottCurriedPhysicalGraphApprox

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
set_option maxHeartbeats 1000000

/-- Exact nested almost-everywhere literal slice identity from the
actual product L² curry and an identified Bochner representative. -/
theorem curry_product_representative_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(u:P)
    (G:Space 3→F)(hG:MemLp G 2 volume)
    (he:physicalCurryIsometry e u=hG.toLp G):
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),G x y=u (y,x):=by
  have h0:=physical_curry_ae e u
  rw [he] at h0
  filter_upwards [h0,hG.coeFn_toLp,actual_product_memLp_slice u] with x h0 h1 hx
  have heq:G x=productFiberLp u x:=h1.symm.trans h0
  rw [heq,product_fiber_eq_toLp u x hx]
  exact hx.coeFn_toLp

end
end ScottKinetic
#print axioms ScottKinetic.curry_product_representative_ae
