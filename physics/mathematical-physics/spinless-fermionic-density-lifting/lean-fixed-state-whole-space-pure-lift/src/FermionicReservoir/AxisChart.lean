import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Exact first-coordinate Euclidean chart for the reservoir

Avoids silently assuming that an arbitrary first-coordinate formalism is
the Euclidean volume form. The chart is volume-preserving, reads the
first Euclidean coordinate, and sends the first-direction translation
to (t,y) ↦ (t+h,y). No regularity assertion for weak-H¹ slices yet.
-/
open MeasureTheory
open scoped BigOperators

namespace FermionicReservoir

abbrev AxisCell (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

noncomputable def axisSplit (d : ℕ) : EuclideanSpace ℝ (Fin (d+1)) ≃ᵐ AxisCell d :=
  ((EuclideanSpace.measurableEquiv (Fin (d+1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin d)).symm)

theorem axisSplit_measurePreserving (d : ℕ) :
    MeasurePreserving (axisSplit d) volume
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have ha := EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  have hb := volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have hc := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm)
  exact hc.comp (hb.comp ha)

theorem axisSplit_fst {d : ℕ} (x : EuclideanSpace ℝ (Fin (d+1))) :
    (axisSplit d x).1 = x 0 := rfl

theorem axisSplit_snd {d : ℕ} (x : EuclideanSpace ℝ (Fin (d+1))) (i : Fin d) :
    (axisSplit d x).2 i = x i.succ := by
  change x ((0 : Fin (d+1)).succAbove i) = x i.succ
  simp

theorem axisSplit_first_translate {d : ℕ} (x : EuclideanSpace ℝ (Fin (d+1))) (t : ℝ) :
    axisSplit d (x + EuclideanSpace.single 0 t) =
      ((axisSplit d x).1 + t, (axisSplit d x).2) := by
  apply Prod.ext
  · simp [axisSplit_fst, EuclideanSpace.single_apply]
  · apply PiLp.ext
    intro i
    simp [axisSplit_snd, EuclideanSpace.single_apply, Fin.succ_ne_zero]

theorem axisSplit_integral_of_integrable (d : ℕ) (f : AxisCell d → ℝ)
    (h : Integrable f ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    (∫ x : EuclideanSpace ℝ (Fin (d+1)), f (axisSplit d x)) =
      ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin d), f (t,y) := by
  rw [(axisSplit_measurePreserving d).integral_comp']
  exact integral_prod _ h

end FermionicReservoir
