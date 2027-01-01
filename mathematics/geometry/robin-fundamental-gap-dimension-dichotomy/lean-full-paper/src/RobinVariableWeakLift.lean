import RobinVariableWeakGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 1000000
def ambientRestrictGraph (D A : Region dim) (hDA : D.carrier⊆A.carrier) (v : BulkGraph A.carrier) : BulkGraph D.carrier :=
  graphTuple D (endoLpRestrict (Measure.restrict_mono hDA le_rfl) (massMap A.carrier v))
    (fun i=>endoLpRestrict (Measure.restrict_mono hDA le_rfl) (partialMap A.carrier i v))
theorem ambient_restrict_graph_mass (D A : Region dim) (hDA : D.carrier⊆A.carrier) (v : BulkGraph A.carrier) :
    massMap D.carrier (ambientRestrictGraph D A hDA v)=endoLpRestrict (Measure.restrict_mono hDA le_rfl) (massMap A.carrier v) := rfl
theorem ambient_restrict_graph_partial (D A : Region dim) (hDA : D.carrier⊆A.carrier) (v : BulkGraph A.carrier) (i : Fin dim) :
    partialMap D.carrier i (ambientRestrictGraph D A hDA v)=endoLpRestrict (Measure.restrict_mono hDA le_rfl) (partialMap A.carrier i v) := rfl

theorem variable_graph_limit_H1 (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hD₀A : D₀.carrier⊆A.carrier)
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆D₀.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    (u : ∀ n,H1 (D n)) (v : BulkGraph A.carrier)
    (hw : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 (L v))) :
    ambientRestrictGraph D₀ A hD₀A v∈H1 D₀ := by
  let R := endoLpRestrict (show BulkMeasure D₀.carrier≤BulkMeasure A.carrier from Measure.restrict_mono hD₀A le_rfl)
  let f : BulkL2 D₀.carrier := R (massMap A.carrier v)
  let g (i : Fin dim) : BulkL2 D₀.carrier := R (partialMap A.carrier i v)
  have he : graphTuple D₀ ((Lp.memLp f).toLp f) (fun i=>(Lp.memLp (g i)).toLp (g i))=
      ambientRestrictGraph D₀ A hD₀A v := by
    simp only [Lp.toLp_coeFn]
    rfl
  rw [←he]
  apply weak_H1_lift
  intro i φ hφ hc hD
  have H := variable_graph_limit_weak A D D₀ hDA hD₀A hInside u v hw i φ hφ hc hD
  change bulkPair D₀ φ hφ.continuous (g i) = -bulkPair D₀ (bulkPartial i φ) (partial_continuous hφ i) f at H
  rw [bulk_pair_integral,bulk_pair_integral] at H
  simpa only [mul_comm (φ _) (g i _),mul_comm (bulkPartial i φ _) (f _)] using H
#print axioms ambient_restrict_graph_mass
#print axioms ambient_restrict_graph_partial
#print axioms variable_graph_limit_H1
end RobinFull
