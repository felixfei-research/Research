import FermionicRecovery.ActualOneBodyWeakAxisTools
import FermionicRecovery.ActualMinimumSlackFisher
import FermionicRecovery.MinimumRatioWeightedConvergence

/-!
# Fixed-ε actual scalar slack is strongly H¹-continuous at a density root
This is the literal nonnegative d used in the physical deficit, with a
genuine weak derivative. For arbitrary strong H¹ convergence of positive
roots b_k to a, d_k tends strongly to √ε a. The proof does not divide by
a derivative on the root zero set, or assume an a.e. convergent original
sequence or convergence of formal symbolic derivatives.
-/
open MeasureTheory Filter Set Function
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1400000

variable {d : ℕ}

theorem literal_scalar_slack_fixed_scale_strongH1_axis
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin (d+1))
    (a da : PhysicalPoint d → ℝ) (b db : ℕ → PhysicalPoint d → ℝ)
    (ha : Measurable a) (hda : Measurable da) (hb : ∀ k, Measurable (b k))
    (hdb : ∀ k, Measurable (db k))
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ k x, 0 ≤ b k x)
    (ha₂ : Integrable (fun x => a x^2) volume) (hda₂ : Integrable (fun x => da x^2) volume)
    (hb₂ : ∀ k, Integrable (fun x => (b k x)^2) volume)
    (hdb₂ : ∀ k, Integrable (fun x => (db k x)^2) volume)
    (hAW : IsWeakEuclidCoordDerivative i a da)
    (hBW : ∀ k, IsWeakEuclidCoordDerivative i (b k) (db k))
    (hL : Tendsto (fun k => ∫ x, (b k x-a x)^2) atTop (𝓝 0))
    (hH : Tendsto (fun k => ∫ x, (db k x-da x)^2) atTop (𝓝 0)) :
    let D (k : ℕ) (x : PhysicalPoint d) := minimumSlackRoot ε (a x) (b k x)
    Tendsto (fun k => ∫ x, (D k x-√ε*a x)^2) atTop (𝓝 0) ∧
    ∃ g : ℕ → PhysicalPoint d → ℝ,
      (∀ k, Measurable (g k) ∧ Integrable (fun x => (g k x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (D k) (g k)) ∧
      Tendsto (fun k => ∫ x, (g k x-√ε*da x)^2) atTop (𝓝 0) := by
  let v : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
  let D (k : ℕ) (x : PhysicalPoint d) := minimumSlackRoot ε (a x) (b k x)
  let F (k : ℕ) (x : PhysicalPoint d) := D k x-√ε*b k x
  let e (k : ℕ) (x : PhysicalPoint d) := db k x-da x
  let s (k : ℕ) (x : PhysicalPoint d) := minimumDefectRatio (b k x) (a x)
  have hT (w : PhysicalPoint d) : MeasurePreserving (fun x : PhysicalPoint d => x+w) volume volume :=
    measurePreserving_add_right _ _
  let hAL := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  let hDaL := (memLp_two_iff_integrable_sq hda.aestronglyMeasurable).mpr hda₂
  let hBL (k : ℕ) := (memLp_two_iff_integrable_sq (hb k).aestronglyMeasurable).mpr (hb₂ k)
  let hDbL (k : ℕ) := (memLp_two_iff_integrable_sq (hdb k).aestronglyMeasurable).mpr (hdb₂ k)
  have hZ : ∀ᵐ x ∂volume, a x=0 → da x=0 := by
    exact actual_nonnegative_root_weak_derivative_zero_on_root_zero v a da ha hda ha₂ hda₂ ha₀ hT
      (literal_compact_tests_dense_particle d) hAW
      (actual_weak_body_coordinate_all_step_sq_bound i a da ha hda ha₂ hda₂ hAW)
  have hSmall := (literal_both_weighted_minimum_ratios_tendsto_zero a b da db ha hb ha₀ hb₀
    ha₂ hb₂ hda hdb hda₂ hdb₂ hZ hL hH).2
  have hEach (k : ℕ) :
      ∃ f : PhysicalPoint d → ℝ, Measurable f ∧ Integrable (fun x => f x^2) volume ∧
        IsWeakEuclidCoordDerivative i (F k) f ∧
        (∫ x, f x^2) ≤ (2/ε)*(4*(∫ x, (s k x*db k x)^2)+∫ x, (e k x)^2) := by
    have hW : IsWeakEuclidCoordDerivative i (fun x => b k x-a x) (e k) := by
      have h := literal_weak_test_affine_combination v (b k) a (db k) da
        (hBL k) hAL (hDbL k) hDaL 1 (-1) (hBW k) hAW
      simpa only [one_mul,neg_mul,sub_eq_add_neg,e] using h
    have hp := (actual_weak_body_coordinate_strong_quotients i (b k) (db k) (hb k) (hdb k)
      (hb₂ k) (hdb₂ k) (hBW k)).2
    have he := (actual_weak_body_coordinate_strong_quotients i (fun x => b k x-a x) (e k)
      ((hb k).sub ha) ((hdb k).sub hda) ((hBL k).sub hAL).integrable_sq
      ((hDbL k).sub hDaL).integrable_sq hW).1
    have hReal := literal_minimum_slack_error_weak_energy hε hε₁ v a (b k) (fun x => -db k x) (e k)
      ha (hb k) (hdb k).neg ((hdb k).sub hda) ha₀ (hb₀ k) ha₂ (hb₂ k)
      (by simpa only [neg_sq] using hdb₂ k) ((hDbL k).sub hDaL).integrable_sq hT
      (by simpa only [sub_neg_eq_add] using hp) he
    simpa only [D,F,s,mul_neg,neg_sq] using hReal
  choose f hfM hf₂ hfW hfBound using hEach
  have hfT : Tendsto (fun k => ∫ x, (f k x)^2) atTop (𝓝 0) := by
    have hTop := (((hSmall.const_mul (4:ℝ)).add hH).const_mul (2/ε))
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hfBound
    simpa only [s,e,mul_zero,add_zero] using hTop
  have hDM (k : ℕ) : Measurable (D k) :=
    (hb k).mul (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_const.mul (actual_minimum_defect_ratio_measurable (hb k) ha)).sub
        ((actual_minimum_defect_ratio_measurable (hb k) ha).pow_const 2)))))
  have hD₂ (k : ℕ) : Integrable (fun x => (D k x)^2) volume := by
    apply (hb₂ k).mono' ((hDM k).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (literal_minimum_mask_square_identities hε hε₁ (ha₀ x) (hb₀ k x)).2.2.2.2.2.2
      exact (sq_le_sq₀ h.1 (hb₀ k x)).mpr h.2
  let hDL (k : ℕ) := (memLp_two_iff_integrable_sq (hDM k).aestronglyMeasurable).mpr (hD₂ k)
  have hF₂ (k : ℕ) : Integrable (fun x => (F k x)^2) volume :=
    ((hDL k).sub ((hBL k).const_smul (√ε))).integrable_sq
  have hFT : Tendsto (fun k => ∫ x, (F k x)^2) atTop (𝓝 0) := by
    have hTop := hL.const_mul (1/ε)
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ (by simpa using hTop)
    intro k
    rw [← integral_const_mul]
    apply integral_mono (hF₂ k) (((hBL k).sub hAL).integrable_sq.const_mul _)
    intro x
    change (F k x)^2 ≤ ε⁻¹*(b k-a) x^2
    rw [Pi.sub_apply]
    let t := s k x
    have ht : t∈Icc 0 1 := literal_min_ratio_bounds (hb₀ k x) (ha₀ x)
    have hHref : |ratioSlackProfile ε t-√ε| ≤ t/√ε := by
      have h := literal_ratioSlackProfile_lipschitz hε hε₁ ht
        (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      simpa only [(literal_minimum_mask_values_at_zero_or_diagonal ε 0 0).2.2,
        sub_zero,abs_of_nonneg ht.1] using h
    have hClear : b k x * t = max (b k x-a x) 0 :=
      literal_min_ratio_clears_denominator (hb₀ k x) (ha₀ x)
    have hB : |F k x| ≤ |b k x-a x|/√ε := by
      have hEq : F k x = b k x*(ratioSlackProfile ε t-√ε) := by unfold F D minimumSlackRoot t s; ring
      rw [hEq,abs_mul,abs_of_nonneg (hb₀ k x)]
      calc
        _ ≤ (b k x)*(t/√ε) := mul_le_mul_of_nonneg_left hHref (hb₀ k x)
        _ = max (b k x-a x) 0/√ε := by rw [← mul_div_assoc,hClear]
        _ ≤ _ := div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (Real.sqrt_nonneg _)
    have hSq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hB
    rw [sq_abs,div_pow,sq_abs,Real.sq_sqrt hε.le] at hSq
    exact hSq.trans_eq (by ring)
  have hFew (k : ℕ) : MemLp (f k) 2 volume :=
    (memLp_two_iff_integrable_sq (hfM k).aestronglyMeasurable).mpr (hf₂ k)
  let g (k : ℕ) (x : PhysicalPoint d) := f k x+√ε*db k x
  have hG (k : ℕ) : MemLp (g k) 2 volume := (hFew k).add ((hDbL k).const_smul (√ε))
  have hGW (k : ℕ) : IsWeakEuclidCoordDerivative i (D k) (g k) := by
    have hFL := (hDL k).sub ((hBL k).const_smul (√ε))
    have h := literal_weak_test_affine_combination v (F k) (b k) (f k) (db k)
      hFL (hBL k) (hFew k) (hDbL k) 1 (√ε) (hfW k) (hBW k)
    convert h using 1
    · funext x
      unfold F
      ring
    · funext x
      simp [g]
  have hControl
      (A B A₀ : ℕ → PhysicalPoint d → ℝ)
      (hAA : ∀ k, MemLp (A k) 2 volume) (hBB : ∀ k, MemLp (B k) 2 volume)
      (hAA₀ : ∀ k, MemLp (A₀ k) 2 volume)
      (hEq : ∀ k x, A k x=B k x+√ε*A₀ k x)
      (hB₀ : Tendsto (fun k => ∫ x, (B k x)^2) atTop (𝓝 0))
      (hA₀ : Tendsto (fun k => ∫ x, (A₀ k x)^2) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x, (A k x)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _
      (show Tendsto (fun k => 2*((∫ x, (B k x)^2)+ε*(∫ x, (A₀ k x)^2))) atTop (𝓝 0) by
        simpa only [mul_zero,add_zero] using (hB₀.add (hA₀.const_mul ε)).const_mul (2:ℝ))
    intro k
    rw [← integral_const_mul,← integral_add (hBB k).integrable_sq
      ((hAA₀ k).integrable_sq.const_mul ε),← integral_const_mul]
    apply integral_mono (hAA k).integrable_sq
      ((((hBB k).integrable_sq).add ((hAA₀ k).integrable_sq.const_mul ε)).const_mul _)
    intro x
    change (A k x)^2 ≤ 2*((B k x)^2+ε*(A₀ k x)^2)
    rw [hEq]
    have h := sq_nonneg (B k x-√ε*A₀ k x)
    have hSq : (√ε*A₀ k x)^2 = ε*(A₀ k x)^2 := by rw [mul_pow,Real.sq_sqrt hε.le]
    nlinarith only [h,hSq]
  constructor
  · apply hControl (fun k x => D k x-√ε*a x) F (fun k x => b k x-a x)
      (fun k => (hDL k).sub (hAL.const_smul (√ε)))
      (fun k => (hDL k).sub ((hBL k).const_smul (√ε)))
      (fun k => (hBL k).sub hAL)
      (fun k x => by unfold F; ring) hFT hL
  · refine ⟨g,fun k => ⟨(hfM k).add (measurable_const.mul (hdb k)),(hG k).integrable_sq,hGW k⟩,?_⟩
    exact hControl (fun k x => g k x-√ε*da x) f e (fun k => (hG k).sub (hDaL.const_smul (√ε)))
      hFew (fun k => (hDbL k).sub hDaL) (fun k x => by unfold g e; ring) hfT hH

end FermionicRecovery
