import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
The exact integrability interface adjoining the two slow conditional
endpoint factors to the full fast density for the ordinary fBM lift.
The extra third moment is used under the correct measure; square
integrability of the fast density alone does not give this conclusion.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem endpoint_density_L2_of_L3_and_conditional_square
    (m : Measure X) (γ : Measure Y) [SFinite γ]
    {p : X → ℝ} (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (hp3 : Integrable (fun x ↦ (p x)^3) m)
    {q : X × Y → ℝ} (hq : Measurable q)
    (hRows : ∀ x, Integrable (fun y ↦ (q (x,y))^2) γ)
    {J : X → ℝ} (hJ : Measurable J)
    (hJEq : ∀ x, J x = ∫ y, (q (x,y))^2 ∂γ)
    (hJ2 : MemLp J 2 (m.withDensity (fun x ↦ ENNReal.ofReal (p x)))) :
    MemLp (fun w : X × Y ↦ p w.1 * q w) 2 (m.prod γ) := by
  let n := m.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hpFinite : ∀ᵐ x ∂m, ENNReal.ofReal (p x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hp2 : MemLp p 2 n :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr (by
      apply (integrable_withDensity_iff hp.ennreal_ofReal hpFinite).mpr
      simp_rw [ENNReal.toReal_ofReal (hp₀ _)]
      convert hp3 using 1)
  have hPJ : Integrable (p * J) n := hp2.integrable_mul hJ2
  have hOuter : Integrable (fun x ↦ (p x)^2 * J x) m := by
    have h := (integrable_withDensity_iff hp.ennreal_ofReal hpFinite).mp hPJ
    convert h using 1
    funext x
    rw [Pi.mul_apply,ENNReal.toReal_ofReal (hp₀ x)]
    ring
  have hQ : Measurable (fun w : X × Y ↦ p w.1 * q w) := (hp.comp measurable_fst).mul hq
  apply (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hQ.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun x ↦ ?_
    have hx := (hRows x).const_mul ((p x)^2)
    simpa only [mul_pow] using hx
  · refine hOuter.congr (ae_of_all _ fun x ↦ ?_)
    change (p x)^2 * J x = ∫ y, ‖(p x * q (x,y))^2‖ ∂γ
    rw [hJEq,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by
      change (p x)^2*(q (x,y))^2 = ‖(p x*q (x,y))^2‖
      rw [Real.norm_of_nonneg (sq_nonneg (p x * q (x,y))),mul_pow]

/-- A conditional pushforward is a joint density when each actual
fiber is a density relative to the same terminal reference law. -/
theorem endpoint_conditional_prod_map_withDensity
    (m : Measure X) (γ : Measure Y) [SFinite γ]
    {F : X × Y → Y} (hF : Measurable F) {q : X × Y → ℝ≥0∞} (hq : Measurable q)
    (hFiber : ∀ x, γ.map (fun y ↦ F (x,y)) =
      γ.withDensity (fun y ↦ q (x,y))) :
    (m.prod γ).map (fun z ↦ (z.1,F z)) = (m.prod γ).withDensity q := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hT : Measurable (fun z : X × Y ↦ (z.1,F z)) := measurable_fst.prodMk hF
  have hLg : Measurable (fun z : X × Y ↦ g (z.1,F z)) := hg.comp hT
  have hRg : Measurable (q*g) := hq.mul hg
  rw [lintegral_map hg hT,
    lintegral_withDensity_eq_lintegral_mul _ hq hg,
    lintegral_prod (fun z : X × Y ↦ g (z.1,F z)) hLg.aemeasurable,
    lintegral_prod (q*g) hRg.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (Prod.mk x : Y → X × Y) := measurable_const.prodMk measurable_id
  have he := congrArg (fun ρ : Measure Y ↦ ∫⁻ y, g (x,y) ∂ρ) (hFiber x)
  change
    (∫⁻ y, (g ∘ Prod.mk x) y ∂γ.map (F ∘ Prod.mk x)) =
      ∫⁻ y, (g ∘ Prod.mk x) y ∂γ.withDensity (q ∘ Prod.mk x) at he
  rw [lintegral_map (hg.comp hx) (hF.comp hx),
    lintegral_withDensity_eq_lintegral_mul _ (hq.comp hx) (hg.comp hx)] at he
  exact he

#print axioms endpoint_density_L2_of_L3_and_conditional_square
#print axioms endpoint_conditional_prod_map_withDensity

end PositiveHurstFBM
