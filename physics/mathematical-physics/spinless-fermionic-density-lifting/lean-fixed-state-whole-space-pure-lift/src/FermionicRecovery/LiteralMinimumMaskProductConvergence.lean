import FermionicRecovery.LiteralProductMaskStrongH1
import FermionicRecovery.ActualMinimumMaskQuotients

/-!
# All actual minimum-ratio product masks converge at fixed ε
The mask type at each physical particle is one, keep, or lost. All one-body
gradient hypotheses are discharged by the original strong H¹ roots and
actual finite-difference algebra. The output is strong physical H¹ of
the actual real components, to the requisite product of constants.
-/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1350000

variable {d n : ℕ}

theorem literal_real_minimum_mask_products_converge_at_fixed_scale
    (ψ : PhysicalConfig d n → ℂ) (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (u : PhysicalConfig d n → ℝ) (q : PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (hu : Measurable u) (hU : ∀ X, u X^2 ≤ complexConfigurationProbability ψ X)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (fun X => (q p X)^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2) u (q p))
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
      (∏ j, minimumMask (t j) ε (a (X j)) (b k (X j)))*u X
    let C := ∏ j, equalRootMask (t j) ε
    Tendsto (fun k => ∫ X, (U k X-C*u X)^2) atTop (𝓝 0) ∧
    ∃ q' : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℝ,
      (∀ k p, Measurable (q' k p) ∧ Integrable (fun X => (q' k p X)^2) volume ∧
        IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2) (U k) (q' k p)) ∧
      ∀ p, Tendsto (fun k => ∫ X, (q' k p X-C*q p X)^2) atTop (𝓝 0) := by
  let m (k : ℕ) (j : Fin (n+1)) (x : PhysicalPoint d) := minimumMask (t j) ε (a x) (b k x)
  let c (j : Fin (n+1)) := equalRootMask (t j) ε
  let K (k : ℕ) (p : PhysicalAxis d n) :=
    (2/ε)*((∫ x, (minimumDefectRatio (a x) (b k x)*da p.2 x)^2)+∫ x, (da p.2 x-db k p.2 x)^2)
  have hm (k : ℕ) (j : Fin (n+1)) : Measurable (m k j) :=
    actual_minimumMask_measurable (t j) ε ha (hb k)
  have hmU (k : ℕ) (j : Fin (n+1)) (x : PhysicalPoint d) : m k j x∈Icc 0 1 :=
    actual_minimumMask_mem_unit (t j) hε hε₁ (ha₀ x) (hb₀ k x)
  have hc (j : Fin (n+1)) : c j∈Icc 0 1 := by
    cases h : t j with
    | one => simp [c,h,equalRootMask]
    | keep =>
      have hs : √(1-ε) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hε]⟩
      have hKeep : √(1-ε) ∈ Icc 0 1 := ⟨Real.sqrt_nonneg _,hs⟩
      simpa only [c,h,equalRootMask] using hKeep
    | lost =>
      have hs : √ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using hε₁⟩
      have hLost : √ε ∈ Icc 0 1 := ⟨Real.sqrt_nonneg _,hs⟩
      simpa only [c,h,equalRootMask] using hLost
  have hSub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ j, ∀ᵐ x : PhysicalPoint d ∂volume,
        Tendsto (fun k => m (φ (θ k)) j x) atTop (𝓝 (c j)) := by
    let hHa := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
    let hHb (k : ℕ) := (memLp_two_iff_integrable_sq (hb k).aestronglyMeasurable).mpr (hb₂ k)
    have hB := actual_L2_limit_has_ae_subsequence (b ∘ φ) a (fun k => hHb (φ k)) hHa (by
      simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs] using hL.comp hφ.tendsto_atTop)
    obtain ⟨θ,hθ,hBefore⟩ := hB
    refine ⟨θ,hθ,fun j => ?_⟩
    filter_upwards [hBefore] with x hx
    exact actual_minimumMask_equal_root_limit (t j) hε hε₁ (ha₀ x) (fun k => b (φ (θ k)) x) hx
  have hEach (k : ℕ) (p : PhysicalAxis d n) :=
    literal_mask_quotient_energy_bound_has_true_limit (t p.1) hε hε₁ p.2 a (b k) (da p.2)
      (db k p.2) ha (hb k) (hda p.2) (hdb k p.2) ha₀ (hb₀ k) ha₂ (hb₂ k) (hda₂ p.2)
      (hdb₂ k p.2) (hAW p.2) (hBW k p.2)
  choose E hE hBound using hEach
  have hK (p : PhysicalAxis d n) : Tendsto (fun k => K k p) atTop (𝓝 0) := by
    let v : PhysicalPoint d := EuclideanSpace.single p.2 (1:ℝ)
    have hTr (w : PhysicalPoint d) : MeasurePreserving (fun x : PhysicalPoint d => x+w) volume volume :=
      measurePreserving_add_right _ _
    have hZ := actual_nonnegative_root_weak_derivative_zero_on_root_zero v a (da p.2)
      ha (hda p.2) ha₂ (hda₂ p.2) ha₀ hTr (literal_compact_tests_dense_particle d) (hAW p.2)
      (actual_weak_body_coordinate_all_step_sq_bound p.2 a (da p.2) ha (hda p.2) ha₂ (hda₂ p.2) (hAW p.2))
    have hR := (literal_both_weighted_minimum_ratios_tendsto_zero a b (da p.2) (fun k => db k p.2)
      ha hb ha₀ hb₀ ha₂ hb₂ (hda p.2) (fun k => hdb k p.2) (hda₂ p.2) (fun k => hdb₂ k p.2) hZ hL (hH p.2)).1
    have hD : Tendsto (fun k => ∫ x, (da p.2 x-db k p.2 x)^2) atTop (𝓝 0) := by
      refine (hH p.2).congr fun k => ?_
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    simpa only [K,zero_add,mul_zero] using (hR.add hD).const_mul (2/ε)
  exact literal_real_physical_product_masks_strongH1 ψ hI hPerm a hρ u q hu hU hq
    m c hm hmU hc hSub E K hE hK (fun k p => Eventually.of_forall (hBound k p))

end FermionicRecovery
