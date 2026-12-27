import FrohlichActualOrdinarySpinLT
noncomputable section
set_option maxHeartbeats 900000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

/-- Actual UV-free neutral Fröhlich stability at exactly U=2α
with no external kinetic Lieb--Thirring hypothesis. The ordinary
finite-spin mixed-state constant is the universal real-space value
constructed from the specified tent kernel. -/
theorem actual_neutral_frohlich_full_momentum_unconditional {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(α:ℝ)(hq:0<q)(hα:0<α):
    (1/2:ℝ)*physicalFockGraphKinetic g-
      fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)*physicalFockGraphMass g
      ≤physicalClosedMomentumForm g hg α hα.le:=by
  exact actual_neutral_frohlich_full_momentum_form g hg hN actualOrdinarySpinLTConstant α
    actual_ordinary_spin_LT_constant_pos hq hα (fun n σ=>actual_ordinary_mixed_spin_LT hq)

theorem actual_neutral_frohlich_normalized_momentum_unconditional {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(α:ℝ)(hq:0<q)(hα:0<α)
    (hNorm:physicalFockGraphMass g=1):
    (1/2:ℝ)*physicalFockGraphKinetic g-
      fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)≤
      physicalClosedMomentumForm g hg α hα.le:=by
  simpa only [hNorm,mul_one] using actual_neutral_frohlich_full_momentum_unconditional g hg hN α hq hα

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_neutral_frohlich_full_momentum_unconditional
#print axioms NeutralFrohlichFock.actual_neutral_frohlich_normalized_momentum_unconditional
