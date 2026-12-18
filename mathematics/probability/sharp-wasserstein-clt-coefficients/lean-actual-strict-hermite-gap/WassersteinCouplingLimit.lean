import WassersteinPolyShift

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem change_of_input_error (T : ℕ→Plane→Plane) {p q : ℝ≥0∞}
    (hp : 1≤p) (hpq : p<q) (hqt : q≠∞)
    (hMom : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M)
    (hPres : ∀ᶠ n in atTop, MeasurePreserving (T n) gaussian2 gaussian2) :
    Tendsto (fun n => eLpNorm ((pairedVelocity n-polynomialVelocity) ∘ T n) p gaussian2) atTop (𝓝 0) := by
  refine (pairedVelocity_Lp hp hpq hqt hMom).congr' ?_
  filter_upwards [hPres] with n hn
  have X : Measurable (pairedVelocity n) := by
    have := velocity_meas n
    unfold pairedVelocity E2mk
    fun_prop
  have Y : Measurable polynomialVelocity := by
    unfold polynomialVelocity E2mk hermiteDisplacement
    fun_prop
  exact (eLpNorm_comp_measurePreserving (X.sub Y).aestronglyMeasurable hn).symm

theorem transport_velocity_error (T : ℕ→Plane→Plane) (V : Plane→E2) {p : ℝ≥0∞} (hp : 1≤p)
    (hm : ∀ n, Measurable (T n)) (hv : Measurable V)
    (H1 : Tendsto (fun n => eLpNorm ((pairedVelocity n-polynomialVelocity) ∘ T n) p gaussian2) atTop (𝓝 0))
    (H2 : Tendsto (fun n => eLpNorm (polynomialVelocity ∘ T n-polynomialVelocity) p gaussian2) atTop (𝓝 0))
    (H3 : Tendsto (fun n => eLpNorm (driftVelocity T n - V) p gaussian2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (transportedVelocity T n - (polynomialVelocity+V)) p gaussian2) atTop (𝓝 0) := by
  have H := (H1.add H2).add H3
  simp only [zero_add] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (.of_forall fun _ => zero_le _) (.of_forall fun n => ?_)
  have e : transportedVelocity T n - (polynomialVelocity+V) =
      (((pairedVelocity n-polynomialVelocity) ∘ T n) + (polynomialVelocity ∘ T n-polynomialVelocity)) +
        (driftVelocity T n - V) := by
    rw [transportedVelocity_split]
    funext z
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply]
    abel
  have F : Measurable (pairedVelocity n) := by
    have := velocity_meas n
    unfold pairedVelocity E2mk
    fun_prop
  have G : Measurable polynomialVelocity := by
    unfold polynomialVelocity E2mk hermiteDisplacement
    fun_prop
  have hh := hm n
  have D : Measurable (driftVelocity T n) := by
    unfold driftVelocity E2mk
    fun_prop
  have h1 := ((F.sub G).comp hh).aestronglyMeasurable (μ := gaussian2)
  have h2 := ((G.comp hh).sub G).aestronglyMeasurable (μ := gaussian2)
  have h3 := (D.sub hv).aestronglyMeasurable (μ := gaussian2)
  rw [e]
  exact (eLpNorm_add_le (h1.add h2) h3 hp).trans
    (add_le_add_right (eLpNorm_add_le h1 h2 hp) _)

end HermiteGap
