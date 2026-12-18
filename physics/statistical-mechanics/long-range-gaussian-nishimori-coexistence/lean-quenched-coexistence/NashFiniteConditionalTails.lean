import NashGaussianTailMean
import NashBoxGaugeMeasure
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

/-- Uniform quantitative finite-box tail estimate for the actual thermal Gibbs gauge.
The edge set is arbitrary and can in particular be the external edges removed by truncation. -/
theorem finite_joint_gaussian_tail (n : ℕ) (α β : ℝ) (S : Finset (LocalEdge n))
    {δ : ℝ} (hδ : 0<δ) :
    (∫ p,|∑ e ∈ S, p.1 (internalEdge e) *
        (sign (p.2 (insideSite e.val.1))*sign (p.2 (insideSite e.val.2)))|
         ∂finiteJoint n α β) ≤
      δ + (∑ e ∈ S, (physicalVariance α e:ℝ))/(4*δ) +
        ∑ e ∈ S,|β*(physicalVariance α e:ℝ)| := by
  let F (J : LocalEdge n→ℝ) := |∑ e ∈ S,J e|
  have hmF : Measurable F := (Finset.measurable_sum S (fun e _=>measurable_pi_apply e)).abs
  have HG := finite_gauged_measure_actual n α β
  have HI := internalDisorder_actual n α β
  have E₁ : (∫ p,|∑ e ∈ S, p.1 (internalEdge e) *
      (sign (p.2 (insideSite e.val.1))*sign (p.2 (insideSite e.val.2)))| ∂finiteJoint n α β) =
      ∫ p,F (boxGauge n p) ∂finiteJoint n α β := by
    simp only [F,boxGauge,observationsGauge,boxSpinProjection,internalDisorder,pair,edgeLeft,edgeRight]
    simp_rw [mul_comm (sign _*sign _) (_ : ℝ)]
  rw [E₁,← integral_map HG.measurable.aemeasurable hmF.aestronglyMeasurable,HG.map_eq,
    ← HI.map_eq, integral_map HI.measurable.aemeasurable hmF.aestronglyMeasurable]
  let T := S.map (internalEdge (n:=n))
  have B := gaussian_finite_mean_abs α β T hδ
  simp only [T,Finset.sum_map] at B
  have E₂ (e : LocalEdge n) : (lineVariance α (internalEdge e):ℝ) = physicalVariance α e := by
    have H : lineDistance (internalEdge e) = edgeDistance e := by
      change ((e.val.2.val:ℤ):ℝ)-((e.val.1.val:ℤ):ℝ)=_
      simp [edgeDistance]
    simp [lineVariance,physicalVariance,H]
  simpa only [F,Function.comp_apply,internalDisorder,E₂] using B

#print axioms finite_joint_gaussian_tail
end NishimoriCoexistence
