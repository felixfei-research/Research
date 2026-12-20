import FermionicRecovery.StrongRecoveryFromActualDeficit

/-!
# Reassemble two genuine real weak components into the actual pure state
No real-state assumption is hidden in the recovery proof. This common
bridge is used for both the smooth collision cutoff and the weighted
minimum-ratio product masks. The square error is the literal sum of the
two real errors on physical configuration volume.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1000000

variable {d n : ℕ}

theorem physical_complex_real_im_memLp (u : PhysicalConfig d n → ℂ) (hM : Measurable u)
    (hI : Integrable (complexConfigurationProbability u) volume) :
    MemLp (fun X => (u X).re) 2 volume ∧ MemLp (fun X => (u X).im) 2 volume := by
  have hRe := Complex.continuous_re.measurable.comp hM
  have hIm := Complex.continuous_im.measurable.comp hM
  constructor
  · apply (memLp_two_iff_integrable_sq hRe.aestronglyMeasurable).mpr
    exact hI.mono' (hRe.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (u X)).1)
  · apply (memLp_two_iff_integrable_sq hIm.aestronglyMeasurable).mpr
    exact hI.mono' (hIm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (u X)).2)

theorem literal_complex_actual_L2_split (u v : PhysicalConfig d n → ℂ)
    (hu : Measurable u) (hv : Measurable v)
    (hUI : Integrable (complexConfigurationProbability u) volume)
    (hVI : Integrable (complexConfigurationProbability v) volume) :
    (∫ X, Complex.normSq (u X-v X)) =
      (∫ X, ((u X).re-(v X).re)^2)+(∫ X, ((u X).im-(v X).im)^2) := by
  have huL := physical_complex_real_im_memLp u hu hUI
  have hvL := physical_complex_real_im_memLp v hv hVI
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← pow_two]
  exact integral_add (huL.1.sub hvL.1).integrable_sq (huL.2.sub hvL.2).integrable_sq

theorem literal_complex_H1_from_actual_two_component_recoveries
    (U : ℕ → PhysicalConfig d n → ℂ) (u : PhysicalConfig d n → ℂ)
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hUM : ∀ k, Measurable (U k))
    (hUL : ∀ k, Integrable (complexConfigurationProbability (U k)) volume)
    (hu : Measurable u) (hu₂ : Integrable (complexConfigurationProbability u) volume)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume)
    (e f : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (he : ∀ k p, Measurable (e k p) ∧ Integrable (fun X => (e k p X)^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2)
        (fun X => (U k X).re) (e k p))
    (hf : ∀ k p, Measurable (f k p) ∧ Integrable (fun X => (f k p X)^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2)
        (fun X => (U k X).im) (f k p))
    (hRe : Tendsto (fun k => ∫ X, ((U k X).re-(u X).re)^2) atTop (𝓝 0))
    (hIm : Tendsto (fun k => ∫ X, ((U k X).im-(u X).im)^2) atTop (𝓝 0))
    (hER : ∀ p, Tendsto (fun k => ∫ X, (e k p X-(q p X).re)^2) atTop (𝓝 0))
    (hFI : ∀ p, Tendsto (fun k => ∫ X, (f k p X-(q p X).im)^2) atTop (𝓝 0)) :
    ∃ g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k p, Measurable (g k p) ∧ Integrable (complexConfigurationProbability (g k p)) volume ∧
        complexPhysicalWeakDerivative p (U k) (g k p)) ∧
      Tendsto (fun k => actualPureH1DiffSq (U k) u (g k) q) atTop (𝓝 0) := by
  let g (k : ℕ) (p : PhysicalAxis d n) (X : PhysicalConfig d n) : ℂ :=
    (e k p X : ℂ)+Complex.I*(f k p X : ℂ)
  have hParts (k : ℕ) (p : PhysicalAxis d n) (X : PhysicalConfig d n) :
      (g k p X).re = e k p X ∧ (g k p X).im = f k p X := by
    simp [g,Complex.mul_re,Complex.mul_im]
  have hGM (k : ℕ) (p : PhysicalAxis d n) : Measurable (g k p) :=
    (Complex.continuous_ofReal.measurable.comp (he k p).1).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hf k p).1))
  have hG₂ (k : ℕ) (p : PhysicalAxis d n) : Integrable (complexConfigurationProbability (g k p)) volume := by
    have hEq : complexConfigurationProbability (g k p) =
        (fun X => (e k p X)^2+(f k p X)^2) := by
      funext X
      change Complex.normSq (g k p X) = _
      simp only [Complex.normSq_apply,(hParts k p X).1,(hParts k p X).2,pow_two]
    rw [hEq]
    exact (he k p).2.1.add (hf k p).2.1
  refine ⟨g,fun k p => ⟨hGM k p,hG₂ k p,?_⟩,?_⟩
  · unfold complexPhysicalWeakDerivative
    simp only [(hParts k p _).1,(hParts k p _).2]
    exact ⟨(he k p).2.2,(hf k p).2.2⟩
  have hST : Tendsto (fun k => ∫ X, Complex.normSq (U k X-u X)) atTop (𝓝 0) := by
    have hv : Tendsto (fun k =>
        (∫ X, ((U k X).re-(u X).re)^2)+(∫ X, ((U k X).im-(u X).im)^2))
        atTop (𝓝 (0:ℝ)) := by
      simpa only [zero_add] using hRe.add hIm
    refine hv.congr fun k => ?_
    exact (literal_complex_actual_L2_split (U k) u (hUM k) hu (hUL k) hu₂).symm
  have hGT (p : PhysicalAxis d n) :
      Tendsto (fun k => ∫ X, Complex.normSq (g k p X-q p X)) atTop (𝓝 0) := by
    have hv : Tendsto (fun k =>
        (∫ X, (e k p X-(q p X).re)^2)+(∫ X, (f k p X-(q p X).im)^2))
        atTop (𝓝 (0:ℝ)) := by
      simpa only [zero_add] using (hER p).add (hFI p)
    refine hv.congr fun k => ?_
    rw [literal_complex_actual_L2_split (g k p) (q p) (hGM k p) (hq p).1 (hG₂ k p) (hq p).2]
    simp only [(hParts k p _).1,(hParts k p _).2]
  have hSum := tendsto_finset_sum Finset.univ (fun p _ => hGT p)
  simpa only [actualPureH1DiffSq,Finset.sum_const_zero,add_zero] using hST.add hSum

end FermionicRecovery
