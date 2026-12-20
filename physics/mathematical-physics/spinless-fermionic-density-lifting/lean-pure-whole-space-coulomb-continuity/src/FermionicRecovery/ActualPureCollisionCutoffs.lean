import FermionicRecovery.ActualRealCollisionCutoffConvergence
import FermionicRecovery.StrongRecoveryFromActualDeficit

/-!
# Actual complex cutoff states converge in strong physical H¹

The retained localized state converges to the original pure state; its
complement tends strongly to zero. Both components are genuine, with
their actual two real weak derivatives assembled into one complex
Cartesian derivative for every particle coordinate.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1500000

variable {d n : ℕ}

private theorem complexParts_sq_integrable
    (u : PhysicalConfig d (n+1) → ℂ) (hu : Measurable u)
    (hU : Integrable (complexConfigurationProbability u) volume) :
    Integrable (fun X => (u X).re^2) volume ∧ Integrable (fun X => (u X).im^2) volume := by
  refine ⟨?_,?_⟩
  · exact hU.mono' ((Complex.continuous_re.measurable.comp hu).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (component_squares_le_complexProbability (u X)).1)
  · exact hU.mono' ((Complex.continuous_im.measurable.comp hu).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (component_squares_le_complexProbability (u X)).2)

theorem literal_complex_collision_cutoff_strongH1
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (c : ℕ → PhysicalConfig d (n+1) → ℝ) (γ C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k, ContDiff ℝ ∞ (c k))
    (hcb : ∀ k X, |c k X| ≤ 1)
    (hSlope : ∀ k X v, |fderiv ℝ (c k) X v| ≤ (C/δ k)*‖v‖)
    (hOff : ∀ k X v, 2*δ k < collisionDistance X → c k X = γ ∧ fderiv ℝ (c k) X v = 0)
    (hNear : ∀ k X, |c k X-γ| ≤ 1) :
    let U (k : ℕ) (X : PhysicalConfig d (n+1)) := (c k X : ℂ)*ψ X
    (∀ k, Measurable (U k) ∧ Integrable (complexConfigurationProbability (U k)) volume) ∧
    ∃ g : ℕ → PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ,
      (∀ k p, Measurable (g k p) ∧ Integrable (complexConfigurationProbability (g k p)) volume ∧
        complexPhysicalWeakDerivative p (U k) (g k p)) ∧
      Tendsto (fun k => actualPureH1DiffSq (U k) (fun X => (γ:ℂ)*ψ X) (g k)
        (fun p X => (γ:ℂ)*q p X)) atTop (𝓝 0) := by
  let U (k : ℕ) (X : PhysicalConfig d (n+1)) := (c k X : ℂ)*ψ X
  let A (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) := (q p X).re
  let B (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) := (q p X).im
  let R (X : PhysicalConfig d (n+1)) := (ψ X).re
  let I (X : PhysicalConfig d (n+1)) := (ψ X).im
  let v (p : PhysicalAxis d (n+1)) := latticeCoordinateDirection p.1 p.2
  have hC' (p : PhysicalAxis d (n+1)) : 0 ≤ C*‖v p‖ := mul_nonneg hC (norm_nonneg _)
  have hSlope' (p : PhysicalAxis d (n+1)) (k : ℕ) (X : PhysicalConfig d (n+1)) :
      |fderiv ℝ (c k) X (v p)| ≤ (C*‖v p‖)/δ k :=
    (hSlope k X (v p)).trans_eq (by ring)
  have hR (p : PhysicalAxis d (n+1)) := literal_real_collision_cutoff_convergence ψ q hψ hP hA hq
    (v p) R (A p) (Complex.continuous_re.measurable.comp hψ)
    (Complex.continuous_re.measurable.comp (hq p).1) (complexParts_sq_integrable (q p) (hq p).1 (hq p).2.1).1
    (fun X => (component_squares_le_complexProbability (ψ X)).1) (hq p).2.2.1
    δ hδ hδ₀ c γ (C*‖v p‖) (hC' p) hc hcb (hSlope' p)
    (fun k X hx => hOff k X (v p) hx) hNear
  have hI (p : PhysicalAxis d (n+1)) := literal_real_collision_cutoff_convergence ψ q hψ hP hA hq
    (v p) I (B p) (Complex.continuous_im.measurable.comp hψ)
    (Complex.continuous_im.measurable.comp (hq p).1) (complexParts_sq_integrable (q p) (hq p).1 (hq p).2.1).2
    (fun X => (component_squares_le_complexProbability (ψ X)).2) (hq p).2.2.2
    δ hδ hδ₀ c γ (C*‖v p‖) (hC' p) hc hcb (hSlope' p)
    (fun k X hx => hOff k X (v p) hx) hNear
  choose gR hgR hRT using (fun p => (hR p).2.2)
  choose gI hgI hIT using (fun p => (hI p).2.2)
  let g (k : ℕ) (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) : ℂ :=
    (gR p k X : ℂ)+Complex.I*(gI p k X : ℂ)
  have hgPart (k : ℕ) (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) :
      (g k p X).re = gR p k X ∧ (g k p X).im = gI p k X := by
    simp [g,Complex.mul_re,Complex.mul_im]
  have hUPart (k : ℕ) (X : PhysicalConfig d (n+1)) :
      (U k X).re = c k X*R X ∧ (U k X).im = c k X*I X := by
    simp [U,R,I,Complex.mul_re,Complex.mul_im]
  let p₀ : PhysicalAxis d (n+1) := (0,0)
  have hUL (k : ℕ) : Integrable (complexConfigurationProbability (U k)) volume := by
    have hSq : complexConfigurationProbability (U k) =
        (fun X => (c k X*R X)^2+(c k X*I X)^2) := by
      funext X
      change Complex.normSq (U k X) = _
      simp only [Complex.normSq_apply,(hUPart k X).1,(hUPart k X).2,pow_two]
    rw [hSq]
    exact ((hR p₀).1 k).add ((hI p₀).1 k)
  refine ⟨fun k => ⟨(Complex.continuous_ofReal.measurable.comp
    (hc k).continuous.measurable).mul hψ,hUL k⟩,g,fun k p => ?_,?_⟩
  · refine ⟨(Complex.continuous_ofReal.measurable.comp (hgR p k).2.1).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hgI p k).2.1)),?_,?_⟩
    · have hSq : complexConfigurationProbability (g k p) =
          (fun X => (gR p k X)^2+(gI p k X)^2) := by
        funext X
        change Complex.normSq (g k p X) = _
        simp only [Complex.normSq_apply,(hgPart k p X).1,(hgPart k p X).2,pow_two]
      change Integrable (complexConfigurationProbability (g k p)) volume
      rw [hSq]
      exact (hgR p k).2.2.1.add (hgI p k).2.2.1
    · change IsWeakDirectionalDerivative (μ := volume) (v p)
          (fun X => (U k X).re) (fun X => (g k p X).re) ∧
        IsWeakDirectionalDerivative (μ := volume) (v p)
          (fun X => (U k X).im) (fun X => (g k p X).im)
      have hUR : (fun X => (U k X).re) = (fun X => c k X*R X) :=
        funext fun X => (hUPart k X).1
      have hUI : (fun X => (U k X).im) = (fun X => c k X*I X) :=
        funext fun X => (hUPart k X).2
      have hGR : (fun X => (g k p X).re) = gR p k :=
        funext fun X => (hgPart k p X).1
      have hGI : (fun X => (g k p X).im) = gI p k :=
        funext fun X => (hgPart k p X).2
      rw [hUR,hUI,hGR,hGI]
      exact ⟨(hgR p k).2.2.2,(hgI p k).2.2.2⟩
  have hState (k : ℕ) : (∫ X, Complex.normSq (U k X-(γ:ℂ)*ψ X)) =
      (∫ X, (c k X*R X-γ*R X)^2)+(∫ X, (c k X*I X-γ*I X)^2) := by
    have hRP := ((memLp_two_iff_integrable_sq
      ((hc k).continuous.measurable.mul (Complex.continuous_re.measurable.comp hψ)).aestronglyMeasurable).mpr
      ((hR p₀).1 k)).sub (((memLp_two_iff_integrable_sq
        (Complex.continuous_re.measurable.comp hψ).aestronglyMeasurable).mpr
        (complexParts_sq_integrable ψ hψ hP).1).const_smul γ)
    have hIP := ((memLp_two_iff_integrable_sq
      ((hc k).continuous.measurable.mul (Complex.continuous_im.measurable.comp hψ)).aestronglyMeasurable).mpr
      ((hI p₀).1 k)).sub (((memLp_two_iff_integrable_sq
        (Complex.continuous_im.measurable.comp hψ).aestronglyMeasurable).mpr
        (complexParts_sq_integrable ψ hψ hP).2).const_smul γ)
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← pow_two,
      (hUPart k _).1,(hUPart k _).2,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,R,I]
    exact integral_add hRP.integrable_sq hIP.integrable_sq
  have hGradient (p : PhysicalAxis d (n+1)) (k : ℕ) :
      (∫ X, Complex.normSq (g k p X-(γ:ℂ)*q p X)) =
        (∫ X, (gR p k X-γ*A p X)^2)+(∫ X, (gI p k X-γ*B p X)^2) := by
    have hGRe := ((memLp_two_iff_integrable_sq (hgR p k).2.1.aestronglyMeasurable).mpr
      (hgR p k).2.2.1).sub (((memLp_two_iff_integrable_sq
        (Complex.continuous_re.measurable.comp (hq p).1).aestronglyMeasurable).mpr
        (complexParts_sq_integrable (q p) (hq p).1 (hq p).2.1).1).const_smul γ)
    have hGIm := ((memLp_two_iff_integrable_sq (hgI p k).2.1.aestronglyMeasurable).mpr
      (hgI p k).2.2.1).sub (((memLp_two_iff_integrable_sq
        (Complex.continuous_im.measurable.comp (hq p).1).aestronglyMeasurable).mpr
        (complexParts_sq_integrable (q p) (hq p).1 (hq p).2.1).2).const_smul γ)
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← pow_two,
      (hgPart k p _).1,(hgPart k p _).2,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,A,B]
    exact integral_add hGRe.integrable_sq hGIm.integrable_sq
  have hST : Tendsto (fun k => ∫ X, Complex.normSq (U k X-(γ:ℂ)*ψ X)) atTop (𝓝 0) := by
    simpa only [hState,zero_add] using ((hR p₀).2.1.add (hI p₀).2.1)
  have hGT (p : PhysicalAxis d (n+1)) :
      Tendsto (fun k => ∫ X, Complex.normSq (g k p X-(γ:ℂ)*q p X)) atTop (𝓝 0) := by
    simpa only [hGradient,zero_add] using ((hRT p).add (hIT p))
  have hSum := tendsto_finset_sum Finset.univ (fun p _ => hGT p)
  simpa only [actualPureH1DiffSq,Finset.sum_const_zero,add_zero] using hST.add hSum

end FermionicRecovery
