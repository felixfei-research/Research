import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Bounded

/-!
Translate the original centrally symmetric convex body into the
literal Mathlib Minkowski gauge used by the EHZ rigidity chain. This
translation does not introduce smoothness or strict convexity.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace EHZQuarterTurn
section OriginalConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original compact convex body is the exact unit set of its
actual Minkowski gauge. The same gauge supplies all five regularity
and norm hypotheses of the analytic rigidity theory. -/
theorem actualConvexBody_minkowskiGauge_and_unit_set
    (K : ConvexBody E)
    (hZero : (0 : E) ∈ interior (K : Set E))
    (hSym : ∀ u : E, u ∈ (K : Set E) → -u ∈ (K : Set E)) :
    Continuous (gauge (K : Set E)) ∧
      (∀ u : E, 0 ≤ gauge (K : Set E) u) ∧
      (∀ u : E, gauge (K : Set E) u = 0 → u = 0) ∧
      (∀ (r : ℝ) (u : E), gauge (K : Set E) (r • u) = |r| * gauge (K : Set E) u) ∧
      (∀ u v : E, gauge (K : Set E) (u + v) ≤
        gauge (K : Set E) u + gauge (K : Set E) v) ∧
      {u : E | gauge (K : Set E) u ≤ 1} = (K : Set E) := by
  have hn : (K : Set E) ∈ 𝓝 0 := mem_interior_iff_mem_nhds.mp hZero
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero hn
  have hbal : Balanced ℝ (K : Set E) :=
    (balanced_iff_neg_mem K.convex).mpr fun _ hu => hSym _ hu
  have hb : Bornology.IsVonNBounded ℝ (K : Set E) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ K.isBounded
  refine ⟨continuous_gauge K.convex hn, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u => gauge_nonneg (s := (K : Set E)) u
  · exact fun u hu => (gauge_eq_zero habs hb).mp hu
  · intro r u
    simpa only [Real.norm_eq_abs] using gauge_smul hbal r u
  · exact fun u v => gauge_add_le K.convex habs u v
  · ext u
    change gauge (K : Set E) u ≤ 1 ↔ u ∈ (K : Set E)
    have h : gauge (K : Set E) u ≤ 1 ↔ u ∈ closure (K : Set E) :=
      gauge_le_one_iff_mem_closure K.convex hn
    simpa only [K.isClosed.closure_eq] using h

end OriginalConvexBody
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualConvexBody_minkowskiGauge_and_unit_set
