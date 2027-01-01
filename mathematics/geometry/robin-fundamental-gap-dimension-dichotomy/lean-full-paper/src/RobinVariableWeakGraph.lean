import RobinRestrictedWeakPair
import RobinVariableGraphCompact
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 1000000
theorem variable_graph_limit_weak (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hD₀A : D₀.carrier⊆A.carrier)
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆D₀.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    (u : ∀ n,H1 (D n)) (v : BulkGraph A.carrier)
    (hw : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 (L v)))
    (i : Fin dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hs : tsupport f⊆D₀.carrier) :
    bulkPair D₀ f hf.continuous (endoLpRestrict (Measure.restrict_mono hD₀A le_rfl) (partialMap A.carrier i v))=
      -bulkPair D₀ (bulkPartial i f) (partial_continuous hf i)
        (endoLpRestrict (Measure.restrict_mono hD₀A le_rfl) (massMap A.carrier v)) := by
  let F := bulkPair A f hf.continuous
  let G := bulkPair A (bulkPartial i f) (partial_continuous hf i)
  let P : BulkGraph A.carrier→L[ℝ]ℝ :=
    (innerSL ℝ ((cont_memLp_bounded_region A.compactClosure subset_closure A.open_carrier.measurableSet hf.continuous).toLp f)).comp
      (partialMap A.carrier i)
  let Q : BulkGraph A.carrier→L[ℝ]ℝ :=
    (innerSL ℝ ((cont_memLp_bounded_region A.compactClosure subset_closure A.open_carrier.measurableSet
      (partial_continuous hf i)).toLp (bulkPartial i f))).comp (massMap A.carrier)
  have hE : ∀ᶠ n in atTop,P (ambientGraph (D n) A (u n))=-Q (ambientGraph (D n) A (u n)) := by
    filter_upwards [hInside (tsupport f) hc hs] with n hn
    change bulkPair A f hf.continuous (ambientEmbed (D n) A (partialMap (D n).carrier i (u n).val)) =
      -bulkPair A (bulkPartial i f) (partial_continuous hf i) (ambientEmbed (D n) A (massMap (D n).carrier (u n).val))
    rw [bulk_pair_ambient (D n) A (hDA n),bulk_pair_ambient (D n) A (hDA n)]
    exact graph_weak (D n) (u n) i f hf hc hn
  have H := tendsto_nhds_unique_of_eventuallyEq (hw P) ((hw Q).neg) hE
  change bulkPair A f hf.continuous (partialMap A.carrier i v) =
      -bulkPair A (bulkPartial i f) (partial_continuous hf i) (massMap A.carrier v) at H
  rw [bulk_pair_restrict D₀ A hD₀A f hf.continuous ((subset_tsupport f).trans hs),
    bulk_pair_restrict D₀ A hD₀A (bulkPartial i f) (partial_continuous hf i) ((bulk_partial_support i).trans hs)]
  exact H
#print axioms variable_graph_limit_weak
end RobinFull
