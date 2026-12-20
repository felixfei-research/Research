import FermionicCompactness.ActualComplexPureCompactness
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Actual nonnegative interaction and the pure limit

This is a literal expectation against the squared modulus of the same
complex representative. Fatou also proves integrability of the limiting
interaction when the sequence of actual expectations has a finite limit.
-/
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FermionicCompactness
set_option maxHeartbeats 700000

variable {d n : ℕ}

theorem pure_potential_limit_of_actual_ae
    (V : PhysicalConfig d n → ℝ) (hV : Measurable V) (hV₀ : ∀ X, 0 ≤ V X)
    (u : ℕ → PhysicalConfig d n → ℂ) (v : PhysicalConfig d n → ℂ)
    (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hUI : ∀ k, Integrable (fun X => V X*Complex.normSq (u k X)) volume)
    (hAE : ∀ᵐ X ∂volume, Tendsto (fun k => u k X) atTop (𝓝 (v X)))
    (L : ℝ) (hL : Tendsto (fun k => ∫ X, V X*Complex.normSq (u k X)) atTop (𝓝 L)) :
    Integrable (fun X => V X*Complex.normSq (v X)) volume ∧
      (∫ X, V X*Complex.normSq (v X)) ≤ L := by
  let A (k : ℕ) (X : PhysicalConfig d n) := ENNReal.ofReal (V X*Complex.normSq (u k X))
  let B (X : PhysicalConfig d n) := ENNReal.ofReal (V X*Complex.normSq (v X))
  have hNonneg (ψ : PhysicalConfig d n → ℂ) : ∀ᵐ X ∂volume, 0 ≤ V X*Complex.normSq (ψ X) :=
    Eventually.of_forall fun X => mul_nonneg (hV₀ X) (Complex.normSq_nonneg _)
  have hAM (k : ℕ) : Measurable (A k) :=
    (hV.mul (Complex.continuous_normSq.measurable.comp (hu k))).ennreal_ofReal
  have hReal (k : ℕ) : (∫⁻ X, A k X) = ENNReal.ofReal (∫ X, V X*Complex.normSq (u k X)) :=
    (ofReal_integral_eq_lintegral_ofReal (hUI k) (hNonneg (u k))).symm
  have hAL : Tendsto (fun k => ∫⁻ X, A k X) atTop (𝓝 (ENNReal.ofReal L)) := by
    simpa only [Function.comp_apply, hReal] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
  have hPoint : ∀ᵐ X ∂volume, liminf (fun k => A k X) atTop = B X := by
    filter_upwards [hAE] with X hX
    have hT := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Complex.continuous_normSq.continuousAt.tendsto.comp hX).const_mul (V X))
    exact hT.liminf_eq
  have hLe : (∫⁻ X, B X) ≤ ENNReal.ofReal L := by
    rw [← lintegral_congr_ae hPoint, ← hAL.liminf_eq]
    exact lintegral_liminf_le hAM
  have hBI : Integrable (fun X => V X*Complex.normSq (v X)) volume := by
    refine ⟨(hV.mul (Complex.continuous_normSq.measurable.comp hv)).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (hNonneg v)).mpr (hLe.trans_lt ENNReal.ofReal_lt_top)
  have hL₀ : 0 ≤ L :=
    ge_of_tendsto' hL (fun k => integral_nonneg fun X => mul_nonneg (hV₀ X) (Complex.normSq_nonneg _))
  refine ⟨hBI,(ENNReal.ofReal_le_ofReal_iff hL₀).mp ?_⟩
  simpa only [ofReal_integral_eq_lintegral_ofReal hBI (hNonneg v)] using hLe

end FermionicCompactness
