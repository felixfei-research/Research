import GinibreEdgeWeakDetermining

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace GinibreWall
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MeasurableSingletonClass X]

def stripPointMass (x : X) : FiniteMeasure X :=
  ⟨Measure.dirac x,inferInstance⟩

def stripCountingTuple (k : ℕ) (x : Fin k → X) : FiniteMeasure X :=
  ∑ i, stripPointMass (x i)

theorem stripCountingTuple_integral (k : ℕ) (x : Fin k → X)
    (f : BoundedContinuousFunction X ℝ) :
    ∫ y, f y ∂(stripCountingTuple k x : Measure X) = ∑ i, f (x i) := by
  unfold stripCountingTuple
  have aux (S : Finset (Fin k)) :
      (∫ y, f y ∂(((∑ i ∈ S, stripPointMass (x i)) : FiniteMeasure X) : Measure X)) =
        ∑ i ∈ S, f (x i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hI hS =>
      rw [Finset.sum_insert hI,Finset.sum_insert hI,FiniteMeasure.toMeasure_add,integral_add_measure]
      · rw [hS]
        congr 1
        change (∫ y, f y ∂Measure.dirac (x i)) = _
        exact integral_dirac _ _
      · exact f.integrable _
      · exact f.integrable _
  exact aux Finset.univ

theorem continuous_stripCountingTuple (k : ℕ) :
    Continuous (stripCountingTuple (X := X) k) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [stripCountingTuple_integral]
  exact (continuous_finset_sum _ fun i _ => f.continuous.comp (continuous_apply i)).continuousAt

def stripCountSector (B : Set X) (K : ℕ) : Set (FiniteMeasure X) :=
  ⋃ k ∈ Finset.range (K+1), stripCountingTuple k '' Set.pi univ (fun _ => B)

theorem isCompact_stripCountSector {B : Set X} (hB : IsCompact B) (K : ℕ) :
    IsCompact (stripCountSector B K) := by
  unfold stripCountSector
  exact Finset.isCompact_biUnion _ (fun k _ =>
    (isCompact_univ_pi fun _ => hB).image (continuous_stripCountingTuple k))

end
end GinibreWall
