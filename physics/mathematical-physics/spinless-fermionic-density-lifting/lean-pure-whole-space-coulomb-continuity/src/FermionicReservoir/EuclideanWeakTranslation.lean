import FermionicReservoir.WeakAxisTranslation
import FermionicReservoir.EuclideanWeakAxis

/-!
# Literal Euclidean coordinate shift bound from one weak derivative
The measure-preserving linear chart takes the actual one-coordinate
translation to a real-axis translation. This produces the exact global
L² squared bound in the physical one-body coordinates, not a supplied
positive finite difference or smooth characterization.
-/

open Set Filter MeasureTheory
namespace FermionicReservoir

variable {d : ℕ}

theorem euclidAxisMeasurable_shift_single (i : Fin (d+1))
    (x : EuclideanSpace ℝ (Fin (d+1))) (h : ℝ) :
    euclidAxisMeasurable i (x + EuclideanSpace.single i h) =
      ((euclidAxisMeasurable i x).1+h,(euclidAxisMeasurable i x).2) := by
  apply Prod.ext
  · simp [euclidAxisMeasurable_fst, PiLp.add_apply, EuclideanSpace.single_apply]
  · funext j
    simp [euclidAxisMeasurable_snd, PiLp.add_apply, EuclideanSpace.single_apply, Fin.succAbove_ne]

theorem weakEuclidCoordinate_positive_shift_sq_le (i : Fin (d+1))
    (u a : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (hu : Measurable u) (ha : Measurable a)
    (huI : Integrable (fun z => u z^2) volume) (haI : Integrable (fun z => a z^2) volume)
    (hWeak : IsWeakEuclidCoordDerivative i u a) {h : ℝ} (hh : 0 < h) :
    (∫ x, (u (x + EuclideanSpace.single i h)-u x)^2) ≤ h^2 * ∫ x, a x^2 := by
  let E := euclidAxisMeasurable i
  have hMP : MeasurePreserving E volume (AxisTensorVol (Fin d)) :=
    euclidAxisMeasurable_preserving i
  have hMPi := MeasurePreserving.symm E hMP
  have hBack (x : EuclideanSpace ℝ (Fin (d+1))) :
      E.symm ((E x).1+h,(E x).2) = x + EuclideanSpace.single i h := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (euclidAxisMeasurable_shift_single i x h).symm
  have hL := hMP.integral_comp' (fun z : ℝ × (Fin d → ℝ) =>
    (u (E.symm (z.1+h,z.2)) - u (E.symm z))^2)
  have huT : Integrable (fun z => (u ∘ E.symm) z^2) (AxisTensorVol (Fin d)) :=
    hMPi.integrable_comp_of_integrable huI
  have haT : Integrable (fun z => (a ∘ E.symm) z^2) (AxisTensorVol (Fin d)) :=
    hMPi.integrable_comp_of_integrable haI
  calc
    _ = ∫ z, ((u ∘ E.symm) (z.1+h,z.2)-(u ∘ E.symm) z)^2 ∂(AxisTensorVol (Fin d)) := by
      simpa only [hBack, E.symm_apply_apply, Function.comp_apply] using hL
    _ ≤ h^2 * ∫ z, (a ∘ E.symm) z^2 ∂(AxisTensorVol (Fin d)) :=
      weakFirstAxis_positive_shift_sq_le (u ∘ E.symm) (a ∘ E.symm)
        (hu.comp E.symm.measurable) (ha.comp E.symm.measurable)
        huT haT (euclidCoordWeakDerivative_to_axis i u a hWeak) hh
    _ = _ := congrArg (fun T : ℝ => h^2*T) (hMPi.integral_comp' (fun x => a x^2))

end FermionicReservoir
