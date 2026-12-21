import SteklovGraphBoundary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Finite true Euclidean side measure of Lipschitz graphs, and real trace
integrals (the Rayleigh denominator). -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace SharpSteklov

theorem euclideanGraph_sub (f : ℝ → ℝ) (x y : ℝ) :
    euclideanGraph f x - euclideanGraph f y =
      EuclideanSpace.single (0 : Fin 2) (x-y) + EuclideanSpace.single (1 : Fin 2) (f x-f y) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  change (euclideanGraph f x - euclideanGraph f y) i =
      (EuclideanSpace.single (0 : Fin 2) (x-y) + EuclideanSpace.single (1 : Fin 2) (f x-f y)) i
  fin_cases i <;>
    norm_num [PiLp.add_apply,PiLp.sub_apply,euclideanGraph,EuclideanSpace.single_apply,PiLp.toLp_apply]

theorem lipschitzOn_euclideanGraph {I : Set ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f I) : LipschitzOnWith (1+K) (euclideanGraph f) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := hf.dist_le_mul x hx y hy
  calc
    _ = ‖EuclideanSpace.single (0 : Fin 2) (x-y) +
          EuclideanSpace.single (1 : Fin 2) (f x-f y)‖ := by
      rw [dist_eq_norm,euclideanGraph_sub]
    _ ≤ ‖x-y‖ + ‖f x-f y‖ := by
      simpa only [EuclideanSpace.norm_single] using
        norm_add_le (EuclideanSpace.single (0 : Fin 2) (x-y))
          (EuclideanSpace.single (1 : Fin 2) (f x-f y))
    _ = dist x y + dist (f x) (f y) := by rw [dist_eq_norm,dist_eq_norm]
    _ ≤ ((1+K : ℝ≥0) : ℝ) * dist x y := by
      push_cast
      calc
        _ ≤ dist x y + (K : ℝ)*dist x y := add_le_add_left h _
        _ = _ := by ring

theorem euclideanGraph_measure_finite {I : Set ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f I) (hI : volume I < ∞) :
    Measure.hausdorffMeasure 1 (euclideanGraph f '' I) < ∞ := by
  have h := (lipschitzOn_euclideanGraph hf).hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one
  rw [ENNReal.rpow_one,hausdorffMeasure_real] at h
  exact h.trans_lt (ENNReal.mul_lt_top (by simp) hI)

theorem steklov_actual_euclidean_graph_real_trace
    (I : Set ℝ) (f : ℝ → ℝ) (w : ℝ → ℝ) (hw : Measurable w)
    (hNonneg : ∀ x, 0 ≤ w x)
    (hInt : Integrable (fun z : Plane => w (euclideanX z))
      ((Measure.hausdorffMeasure 1).restrict (euclideanGraph f '' I))) :
    (∫ x in I, w x) ≤ ∫ z in euclideanGraph f '' I, w (euclideanX z) ∂Measure.hausdorffMeasure 1 := by
  let ν := (Measure.hausdorffMeasure 1).restrict (euclideanGraph f '' I)
  have hπ : Measurable euclideanX := euclideanX_lipschitz.continuous.measurable
  have hmap : Integrable w (ν.map euclideanX) :=
    (integrable_map_measure hw.aestronglyMeasurable hπ.aemeasurable).2 hInt
  calc
    _ ≤ ∫ x, w x ∂ν.map euclideanX :=
      integral_mono_measure (steklov_actual_euclidean_graph_mass I f)
        (Filter.Eventually.of_forall hNonneg) hmap
    _ = _ := integral_map hπ.aemeasurable hw.aestronglyMeasurable

#print axioms steklov_actual_euclidean_graph_real_trace

end SharpSteklov
