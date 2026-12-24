import EHZOrdinarySantaloFromPrimalAreaAndScalarWirtinger
import EHZSharpScalarAntiperiodicWirtinger

namespace EHZQuarterTurn

/-- The complete ordinary nonsmooth analytic Santaló chain relative only to
the literal primal support-area identity. The sharp scalar antiperiodic
estimate is now an actual proof dependency, not a hypothesis. -/
theorem ordinary_planar_santalo_from_only_primal_angular_area
    (hArea : PrimalPlanarAngularAreaFormula) : EHZOrdinaryPlanarSantalo :=
  ordinary_planar_santalo_from_primal_area_and_scalar_wirtinger hArea
    sharp_scalar_antiperiodic_wirtinger

#print axioms ordinary_planar_santalo_from_only_primal_angular_area

end EHZQuarterTurn
