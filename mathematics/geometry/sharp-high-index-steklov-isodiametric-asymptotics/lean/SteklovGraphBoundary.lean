import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FinCases

/-!
True Euclidean graph trace comparison for the Steklov cell transfer.
No arclength derivative formula is assumed: projection of each measured
piece onto the x-axis is 1-Lipschitz and onto the corresponding interval
piece. The EuclideanSpace norm is intentional (not the prod max metric).
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SharpSteklov

private theorem project_graph_hausdorff_domination {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (πx : E → ℝ) (hπ : LipschitzWith 1 πx)
    (I : Set ℝ) (g : ℝ → E) (hg : ∀ x ∈ I, πx (g x) = x) :
    volume.restrict I ≤ ((Measure.hausdorffMeasure (X := E) 1).restrict (g '' I)).map πx := by
  apply Measure.le_iff.mpr
  intro A hA
  have hm := hπ.continuous.measurable
  rw [Measure.restrict_apply hA,Measure.map_apply hm hA,
    Measure.restrict_apply (hA.preimage hm)]
  have he : πx '' ((πx ⁻¹' A) ∩ (g '' I)) = A ∩ I := by
    ext x
    constructor
    · rintro ⟨y,⟨hA',hImg⟩,hy⟩
      obtain ⟨z,hz,rfl⟩ := hImg
      have hx : x = z := hy.symm.trans (hg z hz)
      constructor
      · rw [← hy]
        exact hA'
      · rw [hx]
        exact hz
    · rintro ⟨hA',hx⟩
      exact ⟨g x,⟨by simpa only [Set.mem_preimage,hg x hx] using hA',⟨x,hx,rfl⟩⟩,hg x hx⟩
  simpa only [he,hausdorffMeasure_real,ENNReal.coe_one,ENNReal.rpow_one,one_mul] using
    hπ.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one ((πx ⁻¹' A) ∩ (g '' I))

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def euclideanX (z : Plane) : ℝ := z 0
def euclideanY (z : Plane) : ℝ := z 1
def euclideanGraph (f : ℝ → ℝ) (x : ℝ) : Plane := WithLp.toLp 2 ![x,f x]

theorem euclideanX_lipschitz : LipschitzWith 1 euclideanX := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [euclideanX,dist_eq_norm,NNReal.coe_one,one_mul,PiLp.sub_apply] using
    (PiLp.norm_apply_le (u-v) (0 : Fin 2))

theorem euclideanX_euclideanGraph (f : ℝ → ℝ) (x : ℝ) :
    euclideanX (euclideanGraph f x) = x := rfl

theorem euclideanY_euclideanGraph (f : ℝ → ℝ) (x : ℝ) :
    euclideanY (euclideanGraph f x) = f x := rfl

theorem euclideanGraph_continuousOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (euclideanGraph f) I := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact continuous_id.continuousOn
  · exact hf

theorem euclideanGraph_measurableSet_Icc {l r : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
    MeasurableSet (euclideanGraph f '' Icc l r) :=
  (isCompact_Icc.image_of_continuousOn (euclideanGraph_continuousOn hf)).isClosed.measurableSet

theorem steklov_actual_euclidean_graph_mass (I : Set ℝ) (f : ℝ → ℝ) :
    volume.restrict I ≤
      ((Measure.hausdorffMeasure (X := Plane) 1).restrict (euclideanGraph f '' I)).map euclideanX :=
  project_graph_hausdorff_domination euclideanX euclideanX_lipschitz I (euclideanGraph f)
    (fun x _ => euclideanX_euclideanGraph f x)

theorem steklov_actual_euclidean_graph_trace (I : Set ℝ) (f : ℝ → ℝ)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x in I, w x) ≤ ∫⁻ z in euclideanGraph f '' I, w (euclideanX z) ∂Measure.hausdorffMeasure 1 := by
  rw [← lintegral_map hw euclideanX_lipschitz.continuous.measurable]
  exact lintegral_mono' (steklov_actual_euclidean_graph_mass I f) (fun _ => le_rfl)

#print axioms steklov_actual_euclidean_graph_trace

end SharpSteklov
