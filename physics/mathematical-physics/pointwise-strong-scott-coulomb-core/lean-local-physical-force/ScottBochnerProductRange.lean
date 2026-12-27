import ScottPhysicalCoefficientProduct

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
set_option maxHeartbeats 1000000

/-- Strong convergence of literal product-curried fields has a
unique actual product L² limit, by the exact curry isometry and
completeness. No surjectivity of an arbitrary representative needed. -/
theorem product_curry_strong_limit (e:Fin (d+3)≃Fin d⊕Fin 3)(seq:ℕ→P)(v:T)
    (hv:Tendsto (fun n=>physicalCurryIsometry (H:=H) e (seq n)) atTop (𝓝 v)):
    ∃ u:P,Tendsto seq atTop (𝓝 u) ∧ physicalCurryIsometry (H:=H) e u=v:=by
  let J:=physicalCurryIsometry (H:=H) e
  have hC:CauchySeq seq:=by
    have h:=hv.cauchySeq
    rw [Metric.cauchySeq_iff] at h ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=h ε hε
    refine ⟨N,fun m hm n hn=>?_⟩
    rw [←J.isometry.dist_eq (seq m) (seq n)]
    exact hN m hm n hn
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete hC
  refine ⟨u,hu,?_⟩
  exact tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hu) hv

end
end ScottKinetic
#print axioms ScottKinetic.product_curry_strong_limit
