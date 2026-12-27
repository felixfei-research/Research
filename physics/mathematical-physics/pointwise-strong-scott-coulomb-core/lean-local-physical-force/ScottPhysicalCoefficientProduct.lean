import ScottActualKineticSpectatorPair

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "L'" => Lp K 2 (volume:Measure (Space (d+3)))
set_option maxHeartbeats 1000000

/-- Literal bounded coefficient extraction commutes almost everywhere
with the actual physical coordinate product identification. -/
theorem physical_coefficient_product_ae (e:Fin (d+3)≃Fin d⊕Fin 3)
    (S:H→L[ℂ] K)(u:L):
    let J:=physicalCoordinateUnitary (H:=H) e
    let J':=physicalCoordinateUnitary (H:=K) e
    ∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),
      J' (S.compLpL 2 volume u) z=S (J u z):=by
  intro J J'
  let U:=S.compLpL 2 (volume:Measure (Space (d+3))) u
  have hU:∀ᵐ x ∂(volume:Measure (Space (d+3))),U x=S (u x):=S.coeFn_compLpL u
  have hcomp:∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),
      U (sliceEmbed e z.1 z.2)=S (u (sliceEmbed e z.1 z.2)):=
    (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae hU
  filter_upwards [physical_coordinate_unitary_ae e u,physical_coordinate_unitary_ae e U,hcomp] with z h1 h2 h3
  change J u z=u (sliceEmbed e z.1 z.2) at h1
  change J' U z=U (sliceEmbed e z.1 z.2) at h2
  rw [h2,h3,h1]

end
end ScottKinetic
#print axioms ScottKinetic.physical_coefficient_product_ae
