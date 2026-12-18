import SylvesterQuantCount
import SylvesterQuantBridge

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester

/-- Part II: exact printed numerical lower bound for the actual measurable fixed-floor event. -/
theorem flat_floor_exact_quantitative :
    K = T '' convexHull ℝ pentagonVertices ∧
    IsCompact K ∧ Convex ℝ K ∧ planar K = 1 ∧
    (∀ z ∈ K, 0 ≤ z.2) ∧ (∀ x, (x,0) ∈ K ↔ x ∈ Icc 0 1) ∧
    probability univ = 1 ∧ MeasurableSet {z | floorEvent z} ∧
    ENNReal.ofReal (1644157209101/7881787089701) ≤
      probability {z | floorEvent z} :=
  actual_quantitative_from_count distinct_quant_cells

#print axioms fullEvent_measurable
#print axioms pentagon_exact
#print axioms distinct_quant_cells
#print axioms flat_floor_exact_quantitative
end Sylvester
