import RobinThinReflectionTrace
import RobinInteriorWeakHelmholtz
import RobinActualGraphInjective
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 120000
theorem thin_reflect_H1_mass_ae (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    (fun z=>H1Mass (thinPhysicalRegion k D ε hD hε) (thinReflectH1 k D ε hD hε u) z)=ᵐ[BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier]
      fun z=>H1Mass (thinPhysicalRegion k D ε hD hε) u (thinPhysicalReflection k z) := by
  rw [thin_reflect_H1_mass k hD hε u]
  exact thin_reflect_pull_ae k hD hε (H1Mass (thinPhysicalRegion k D ε hD hε) u)
#print axioms thin_reflect_H1_mass_ae
end RobinFull
