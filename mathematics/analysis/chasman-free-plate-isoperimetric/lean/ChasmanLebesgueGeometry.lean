import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Positivity

namespace ChasmanFreePlate
noncomputable section
open Set MeasureTheory Metric
open scoped BigOperators

private def euclideanize (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

def lebesgueRadius {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, (x i)^2)

def lebesgueUnitBall {d : ℕ} (y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | lebesgueRadius (x-y) < 1}

private lemma radius_eq_norm {d : ℕ} (x : Fin d → ℝ) :
    lebesgueRadius x = ‖euclideanize d x‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold lebesgueRadius
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i _
  simp [euclideanize, Real.norm_eq_abs, sq_abs]

private lemma radius_distance {d : ℕ} (x y : Fin d → ℝ) :
    lebesgueRadius (x-y) = dist (euclideanize d x) (euclideanize d y) := by
  rw [radius_eq_norm, dist_eq_norm, map_sub]

private lemma ball_preimage {d : ℕ} (y : Fin d → ℝ) :
    lebesgueUnitBall y = euclideanize d ⁻¹' ball (euclideanize d y) 1 := by
  ext x
  simp only [lebesgueUnitBall, mem_setOf_eq, mem_preimage, mem_ball, radius_distance]

theorem actual_lebesgue_sphere_null {d : ℕ} (y : Fin d → ℝ) :
    volume {x | lebesgueRadius (x-y) = 1} = 0 := by
  let e := euclideanize d
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.map e volume
  letI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have H := μ.addHaar_sphere_of_ne_zero (e y) (r := 1) one_ne_zero
  change (Measure.map e volume) (sphere (e y) 1) = 0 at H
  rw [Measure.map_apply e.continuous.measurable isClosed_sphere.measurableSet] at H
  have E : {x | lebesgueRadius (x-y) = 1} = e ⁻¹' sphere (e y) 1 := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_sphere, radius_distance, e]
  rw [E]
  exact H

theorem actual_lebesgue_unit_volume_eq {d : ℕ} (y : Fin d → ℝ) :
    volume (lebesgueUnitBall y) = volume (lebesgueUnitBall (0 : Fin d → ℝ)) := by
  have E : lebesgueUnitBall y = (fun x => x + -y) ⁻¹' lebesgueUnitBall 0 := by
    ext x
    simp only [lebesgueUnitBall, mem_setOf_eq, mem_preimage, sub_zero, sub_eq_add_neg, neg_zero, add_zero]
  rw [E, measure_preimage_add_right]

theorem actual_lebesgue_ball_regular {d : ℕ} (y : Fin d → ℝ) :
    interior (closure (lebesgueUnitBall y)) = lebesgueUnitBall y := by
  let e := (euclideanize d).toHomeomorph
  rw [ball_preimage]
  change interior (closure (e ⁻¹' ball (e y) 1)) = e ⁻¹' ball (e y) 1
  rw [← e.preimage_closure, ← e.preimage_interior, closure_ball _ one_ne_zero,
    interior_closedBall _ one_ne_zero]

private lemma subset_closure_of_null_diff {d : ℕ} {U V : Set (Fin d → ℝ)}
    (hU : IsOpen U) (h : volume (U \ V) = 0) : U ⊆ closure V := by
  intro x hx
  by_contra hn
  have ho : IsOpen (U \ closure V) := hU.sdiff isClosed_closure
  have hp : 0 < volume (U \ closure V) :=
    ho.measure_pos volume ⟨x,hx,hn⟩
  have hle : U \ closure V ⊆ U \ V := by
    intro z hz
    exact ⟨hz.1, fun hv => hz.2 (subset_closure hv)⟩
  exact (ne_of_gt hp) (measure_mono_null hle h)

/-- Ordinary Lebesgue regular-open rigidity: no geometric equality premise. -/
theorem actual_lebesgue_domain_rigidity {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : Ω = interior (closure Ω)) (y : Fin d → ℝ)
    (h1 : volume (Ω \ lebesgueUnitBall y) = 0)
    (h2 : volume (lebesgueUnitBall y \ Ω) = 0) :
    Ω = lebesgueUnitBall y := by
  have hO : IsOpen Ω := hΩ.symm ▸ isOpen_interior
  have hB : IsOpen (lebesgueUnitBall y) := by
    rw [ball_preimage]; exact isOpen_ball.preimage (euclideanize d).continuous
  have hcl : closure Ω = closure (lebesgueUnitBall y) := by
    apply Subset.antisymm
    · exact closure_minimal (subset_closure_of_null_diff hO h1) isClosed_closure
    · exact closure_minimal (subset_closure_of_null_diff hB h2) isClosed_closure
  calc
    Ω = interior (closure Ω) := hΩ
    _ = interior (closure (lebesgueUnitBall y)) := by rw [hcl]
    _ = lebesgueUnitBall y := actual_lebesgue_ball_regular y

#print axioms actual_lebesgue_sphere_null
#print axioms actual_lebesgue_unit_volume_eq
#print axioms actual_lebesgue_domain_rigidity
end
end ChasmanFreePlate
