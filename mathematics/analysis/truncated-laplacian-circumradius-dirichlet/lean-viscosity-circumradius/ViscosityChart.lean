import AxialChart
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Rayleigh form of the largest-Hessian lower-test inequality:
for a real symmetric Hessian, all unit directional curvatures are bounded
above by its largest eigenvalue. -/
def LargestHessianSupersolution (Ω : Set V) (μ : ℝ) (u : V → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (G : V → ℝ), G x = u x →
    (∀ᶠ y in 𝓝 x, G y ≤ u y) → ContDiffAt ℝ 2 G x →
    ∀ e : V, ‖e‖ = 1 → ∀ t : ℝ,
      deriv (deriv (fun s : ℝ => G (x + (s-t) • e))) t + μ * u x ≤ 0

theorem viscosity_to_chart {Ω : Set V} {μ : ℝ} {u : V → ℝ}
    (hv : LargestHessianSupersolution Ω μ u) {e x : V} (he : ‖e‖ = 1)
    {a b ε : ℝ} (hΩ : ∀ t ∈ Ioo a b, ∀ y ∈ Metric.ball (0 : transverseSpace e) ε,
      x + chart e (t,y) ∈ Ω) :
    CylinderLowerTest a b ε μ (fun z => u (x + chart e z)) := by
  intro t ht y hy g P heq hev hg
  let X := x + chart e (t,y)
  let Q : V → ℝ × transverseSpace e := fun z => invChart e he (z-x)
  let G : V → ℝ := fun z => g (Q z).1 * Real.exp (-P * ‖(Q z).2‖^2)
  have hQ : ContDiff ℝ 2 Q := (invChart e he).contDiff.comp (contDiff_id.sub contDiff_const)
  have hG : ContDiff ℝ 2 G :=
    (hg.comp (contDiff_fst.comp hQ)).mul
      ((contDiff_const.mul ((contDiff_snd.comp hQ).norm_sq ℝ)).exp)
  have hQX : Q X = (t,y) := by
    change invChart e he (x + chart e (t,y) - x) = (t,y)
    rw [add_sub_cancel_left,invChart_chart he]
  have heG : G X = u X := by simpa [G,hQX,X] using heq
  have htest : ∀ᶠ z in 𝓝 X, G z ≤ u z := by
    have hQ' : Tendsto Q (𝓝 X) (𝓝 (t,y)) := hQX ▸ hQ.continuous.continuousAt
    have H := hQ'.eventually hev
    filter_upwards [H] with z hz
    change G z ≤ u (x + chart e (Q z)) at hz
    change G z ≤ u (x + chart e (invChart e he (z-x))) at hz
    simpa only [chart_invChart he, add_sub_cancel] using hz
  have hline : (fun s : ℝ => G (X + (s-t) • e)) =
      fun s => g s * Real.exp (-P * ‖y‖^2) := by
    funext s
    have hq : Q (X + (s-t) • e) = (s,y) := by
      change invChart e he (X + (s-t) • e - x) = (s,y)
      rw [show X + (s-t) • e - x = (X-x)+(s-t) • e by abel,
        invChart_axis_move he]
      change ((Q X).1+(s-t),(Q X).2) = (s,y)
      rw [hQX]; congr 1; ring
    simp [G,hq]
  have H := hv X (hΩ t ht y hy) G heG htest hG.contDiffAt e he t
  rw [hline] at H
  have hd : deriv (fun s => g s * Real.exp (-P*‖y‖^2)) =
      fun s => deriv g s * Real.exp (-P*‖y‖^2) := by
    funext s
    exact (((hg.differentiable (by decide)) s).hasDerivAt.mul_const _).deriv
  rw [hd] at H
  have hg' : Differentiable ℝ (deriv g) := by
    have hf := hg.fderiv_right (m := 1) (by decide)
    have hs : ContDiff ℝ 1 (fun s => fderiv ℝ g s 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff).comp hf
    exact hs.differentiable (by decide)
  rw [((hg' t).hasDerivAt.mul_const _).deriv] at H
  exact H

end
end TruncatedCircumradius
