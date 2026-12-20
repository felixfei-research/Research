import FermionicRecovery.LiteralMinimumMaskProductConvergence
import FermionicRecovery.TrueComplexH1FromComponents

/-!
# The complex product masks themselves converge strongly in physical H¹
One original density controls all real weights, even after a collision
cutoff. The two actual real derivative families are reassembled into
the genuine complex state and its weak Cartesian derivatives. This
does not presume real representatives or independent particles.
-/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1250000

variable {d n : ℕ}

theorem physical_real_multiplier_complex_probability
    (w : PhysicalConfig d n → ℝ) (u : PhysicalConfig d n → ℂ) (X : PhysicalConfig d n) :
    Complex.normSq ((w X : ℂ)*u X) = (w X)^2*Complex.normSq (u X) := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

theorem literal_complex_minimum_mask_products_converge_at_fixed_scale
    (ψ : PhysicalConfig d n → ℂ) (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu : Measurable u) (hU : ∀ X, complexConfigurationProbability u X ≤ complexConfigurationProbability ψ X)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p u (q p))
    (a : PhysicalPoint d → ℝ) (b : ℕ → PhysicalPoint d → ℝ)
    (da : Fin (d+1) → PhysicalPoint d → ℝ) (db : ℕ → Fin (d+1) → PhysicalPoint d → ℝ)
    (ha : Measurable a) (hb : ∀ k, Measurable (b k)) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ k x, 0 ≤ b k x)
    (ha₂ : Integrable (fun x => a x^2) volume) (hb₂ : ∀ k, Integrable (fun x => (b k x)^2) volume)
    (hda : ∀ i, Measurable (da i)) (hdb : ∀ k i, Measurable (db k i))
    (hda₂ : ∀ i, Integrable (fun x => (da i x)^2) volume)
    (hdb₂ : ∀ k i, Integrable (fun x => (db k i x)^2) volume)
    (hAW : ∀ i, IsWeakEuclidCoordDerivative i a (da i))
    (hBW : ∀ k i, IsWeakEuclidCoordDerivative i (b k) (db k i))
    (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (hL : Tendsto (fun k => ∫ x, (b k x-a x)^2) atTop (𝓝 0))
    (hH : ∀ i, Tendsto (fun k => ∫ x, (db k i x-da i x)^2) atTop (𝓝 0))
    (t : Fin (n+1) → MinimumMaskKind) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let U (k : ℕ) (X : PhysicalConfig d n) :=
      (((∏ j, minimumMask (t j) ε (a (X j)) (b k (X j))) : ℝ):ℂ)*u X
    let C := ∏ j, equalRootMask (t j) ε
    (∀ k, Measurable (U k) ∧ Integrable (complexConfigurationProbability (U k)) volume) ∧
    ∃ q' : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k p, Measurable (q' k p) ∧ Integrable (complexConfigurationProbability (q' k p)) volume ∧
        complexPhysicalWeakDerivative p (U k) (q' k p)) ∧
      Tendsto (fun k => actualPureH1DiffSq (U k) (fun X => (C:ℂ)*u X) (q' k)
        (fun p X => (C:ℂ)*q p X)) atTop (𝓝 0) := by
  let m (k : ℕ) (j : Fin (n+1)) (x : PhysicalPoint d) := minimumMask (t j) ε (a x) (b k x)
  let W (k : ℕ) := actualBodyMaskProduct (m k)
  let U (k : ℕ) (X : PhysicalConfig d n) := (W k X:ℂ)*u X
  let C := ∏ j, equalRootMask (t j) ε
  have hWe (k : ℕ) : Measurable (W k) :=
    actualBodyMaskProduct_measurable _ (fun j => actual_minimumMask_measurable (t j) ε ha (hb k))
  have hUM (k : ℕ) : Measurable (U k) := (Complex.continuous_ofReal.measurable.comp (hWe k)).mul hu
  have hu₂ : Integrable (complexConfigurationProbability u) volume := by
    apply hI.mono' (Complex.continuous_normSq.measurable.comp hu).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      change ‖Complex.normSq (u X)‖ ≤ Complex.normSq (ψ X)
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg (u X))]
      exact hU X
  have hU₂ (k : ℕ) : Integrable (complexConfigurationProbability (U k)) volume := by
    apply hu₂.mono' (Complex.continuous_normSq.measurable.comp (hUM k)).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      change ‖Complex.normSq (U k X)‖ ≤ Complex.normSq (u X)
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg (U k X))]
      change Complex.normSq ((W k X : ℂ)*u X) ≤ Complex.normSq (u X)
      rw [physical_real_multiplier_complex_probability (W k) u X]
      have hM := actualBodyMaskProduct_in_unit (m k)
        (fun j x => actual_minimumMask_mem_unit (t j) hε hε₁ (ha₀ x) (hb₀ k x)) X
      have hQ : W k X^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hM.1 zero_le_one).mpr hM.2
      exact (mul_le_mul_of_nonneg_right hQ (Complex.normSq_nonneg _)).trans_eq (one_mul _)
  have hRe := literal_real_minimum_mask_products_converge_at_fixed_scale ψ hI hPerm
    (fun X => (u X).re) (fun p X => (q p X).re) (Complex.continuous_re.measurable.comp hu)
    (fun X => (component_squares_le_complexProbability (u X)).1.trans (hU X))
    (fun p => ⟨Complex.continuous_re.measurable.comp (hq p).1,
      (physical_complex_real_im_memLp (q p) (hq p).1 (hq p).2.1).1.integrable_sq,(hq p).2.2.1⟩)
    a b da db ha hb ha₀ hb₀ ha₂ hb₂ hda hdb hda₂ hdb₂ hAW hBW hρ hL hH t hε hε₁
  have hIm := literal_real_minimum_mask_products_converge_at_fixed_scale ψ hI hPerm
    (fun X => (u X).im) (fun p X => (q p X).im) (Complex.continuous_im.measurable.comp hu)
    (fun X => (component_squares_le_complexProbability (u X)).2.trans (hU X))
    (fun p => ⟨Complex.continuous_im.measurable.comp (hq p).1,
      (physical_complex_real_im_memLp (q p) (hq p).1 (hq p).2.1).2.integrable_sq,(hq p).2.2.2⟩)
    a b da db ha hb ha₀ hb₀ ha₂ hb₂ hda hdb hda₂ hdb₂ hAW hBW hρ hL hH t hε hε₁
  obtain ⟨hSR,e,he,hER⟩ := hRe
  obtain ⟨hSI,f,hf,hFI⟩ := hIm
  have hCscale (f : PhysicalConfig d n → ℂ) :
      complexConfigurationProbability (fun X => (C:ℂ)*f X) =
        (fun X => C^2*complexConfigurationProbability f X) := by
    funext X
    change Complex.normSq ((C:ℂ)*f X) = C^2*Complex.normSq (f X)
    exact physical_real_multiplier_complex_probability (fun _ => C) f X
  have hUM' : Measurable (fun X => (C:ℂ)*u X) := measurable_const.mul hu
  have hUI' : Integrable (complexConfigurationProbability (fun X => (C:ℂ)*u X)) volume := by
    rw [hCscale u]
    exact hu₂.const_mul _
  have hq' (p : PhysicalAxis d n) : Measurable (fun X => (C:ℂ)*q p X) ∧
      Integrable (complexConfigurationProbability (fun X => (C:ℂ)*q p X)) volume := by
    refine ⟨measurable_const.mul (hq p).1,?_⟩
    rw [hCscale (q p)]
    exact (hq p).2.1.const_mul _
  have hUP (k : ℕ) (X : PhysicalConfig d n) :
      (U k X).re = W k X*(u X).re ∧ (U k X).im = W k X*(u X).im := by
    simp [U,Complex.mul_re,Complex.mul_im]
  refine ⟨fun k => ⟨hUM k,hU₂ k⟩, ?_⟩
  apply literal_complex_H1_from_actual_two_component_recoveries U _ _ hUM hU₂ hUM' hUI' hq' e f
  · simpa only [(hUP _ _).1,W,actualBodyMaskProduct,m] using he
  · simpa only [(hUP _ _).2,W,actualBodyMaskProduct,m] using hf
  · simpa only [(hUP _ _).1,W,actualBodyMaskProduct,m,C,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using hSR
  · simpa only [(hUP _ _).2,W,actualBodyMaskProduct,m,C,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] using hSI
  · simpa only [C,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hER
  · simpa only [C,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using hFI

end FermionicRecovery
