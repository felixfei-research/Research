import FermionicRecovery.ActualProductMaskWeakKinetic
import FermionicRecovery.ActualOneBodyWeakAxisTools
import FermionicRecovery.MinimumRatioWeightedConvergence

/-!
# Strong H¹ convergence of one genuine product mask in physical space
The finite mask weights converge after the actual coordinate projections.
The one-body gradient errors, charged by the true physical marginal,
then yield derivatives of the actual product states with no supplied
product-gradient formula. This is used for the single kept state and each
explicit lost state, not arbitrary replacement envelopes.
-/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1500000

variable {d n : ℕ}

theorem actual_body_mask_product_weighted_energy_tendsto_zero
    (m : ℕ → Fin (n+1) → PhysicalPoint d → ℝ) (c : Fin (n+1) → ℝ)
    (hm : ∀ k j, Measurable (m k j)) (hmU : ∀ k j x, m k j x∈Icc 0 1)
    (hc : ∀ j, c j∈Icc 0 1)
    (hSub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ j, ∀ᵐ x : PhysicalPoint d ∂volume, Tendsto (fun k => m (φ (θ k)) j x) atTop (𝓝 (c j)))
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u) (hu₂ : Integrable (fun X => u X^2) volume) :
    Tendsto (fun k => ∫ X, ((actualBodyMaskProduct (m k) X-∏ j, c j)*u X)^2) atTop (𝓝 0) := by
  let C := ∏ j, c j
  have hC : C∈Icc 0 1 :=
    ⟨Finset.prod_nonneg (fun j _ => (hc j).1),Finset.prod_le_one (fun j _ => (hc j).1) (fun j _ => (hc j).2)⟩
  have hWd (k : ℕ) (X : PhysicalConfig d n) : |actualBodyMaskProduct (m k) X-C| ≤ 1 := by
    have hP := actualBodyMaskProduct_in_unit (m k) (hmU k) X
    apply abs_le.mpr
    constructor <;> linarith only [hP.1,hP.2,hC.1,hC.2]
  apply real_sequence_tendsto_of_all_subseq_have_tendsto_subseq
  intro φ hφ
  obtain ⟨θ,hθ,hA⟩ := hSub φ hφ
  refine ⟨θ,hθ,?_⟩
  let f (k : ℕ) (X : PhysicalConfig d n) :=
    ((actualBodyMaskProduct (m (φ (θ k))) X-C)*u X)^2
  have hF (k : ℕ) : AEStronglyMeasurable (f k) volume :=
    ((((actualBodyMaskProduct_measurable _ (hm _)).sub measurable_const).mul hu).pow_const 2).aestronglyMeasurable
  have hB (k : ℕ) : ∀ᵐ X : PhysicalConfig d n ∂volume, ‖f k X‖ ≤ u X^2 :=
    Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hSQ : (actualBodyMaskProduct (m (φ (θ k))) X-C)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using
          (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hWd (φ (θ k)) X)
      change (_*u X)^2 ≤ _
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hSQ (sq_nonneg _)).trans_eq (one_mul _)
  have hA' : ∀ᵐ X : PhysicalConfig d n ∂volume, ∀ j,
      Tendsto (fun k => m (φ (θ k)) j (X j)) atTop (𝓝 (c j)) := by
    apply ae_all_iff.mpr
    intro j
    have hQ : Measure.QuasiMeasurePreserving (fun X : PhysicalConfig d n => X j) volume volume :=
      Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => (volume : Measure (PhysicalPoint d))) j
    exact hQ.ae (hA j)
  have hFT : ∀ᵐ X : PhysicalConfig d n ∂volume, Tendsto (fun k => f k X) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hA'] with X hX
    have hT := tendsto_finset_prod Finset.univ (fun j _ => hX j)
    have h := (((hT.sub (tendsto_const_nhds (x := C))).mul_const (u X)).pow 2)
    simpa only [f,C,actualBodyMaskProduct,sub_self,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] using h
  simpa only [f,C,integral_zero] using tendsto_integral_of_dominated_convergence _ hF hu₂ hB hFT

theorem literal_real_physical_product_masks_strongH1
    (ψ : PhysicalConfig d n → ℂ) (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (a : PhysicalPoint d → ℝ) (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (u : PhysicalConfig d n → ℝ) (q : PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (hu : Measurable u) (hU : ∀ X, u X^2 ≤ complexConfigurationProbability ψ X)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (fun X => (q p X)^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2) u (q p))
    (m : ℕ → Fin (n+1) → PhysicalPoint d → ℝ) (c : Fin (n+1) → ℝ)
    (hm : ∀ k j, Measurable (m k j)) (hmU : ∀ k j x, m k j x∈Icc 0 1)
    (hc : ∀ j, c j∈Icc 0 1)
    (hSub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ j, ∀ᵐ x : PhysicalPoint d ∂volume, Tendsto (fun k => m (φ (θ k)) j x) atTop (𝓝 (c j)))
    (L : ℕ → PhysicalAxis d n → ℕ → ℝ) (K : ℕ → PhysicalAxis d n → ℝ)
    (hL : ∀ k p, Tendsto (L k p) atTop (𝓝 (K k p)))
    (hK : ∀ p, Tendsto (fun k => K k p) atTop (𝓝 0))
    (hBound : ∀ k p, ∀ᶠ j in atTop,
      (∫ x, (literalForwardQuotient (EuclideanSpace.single p.2 (1:ℝ)) (m k p.1) j x*a x)^2) ≤ L k p j) :
    let U (k : ℕ) (X : PhysicalConfig d n) := actualBodyMaskProduct (m k) X*u X
    let C := ∏ j, c j
    Tendsto (fun k => ∫ X, (U k X-C*u X)^2) atTop (𝓝 0) ∧
    ∃ q' : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℝ,
      (∀ k p, Measurable (q' k p) ∧ Integrable (fun X => (q' k p X)^2) volume ∧
        IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection p.1 p.2) (U k) (q' k p)) ∧
      ∀ p, Tendsto (fun k => ∫ X, (q' k p X-C*q p X)^2) atTop (𝓝 0) := by
  let U (k : ℕ) (X : PhysicalConfig d n) := actualBodyMaskProduct (m k) X*u X
  let C := ∏ j, c j
  let D (k : ℕ) (X : PhysicalConfig d n) := (actualBodyMaskProduct (m k) X-C)*u X
  have hC : C∈Icc 0 1 :=
    ⟨Finset.prod_nonneg (fun j _ => (hc j).1),Finset.prod_le_one (fun j _ => (hc j).1) (fun j _ => (hc j).2)⟩
  have hu₂ : Integrable (fun X => u X^2) volume := by
    apply hI.mono' (hu.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hU X
  have hT (W : PhysicalConfig d n) : MeasurePreserving (fun X : PhysicalConfig d n => X+W) volume volume :=
    physicalConfiguration_translation_preserving W
  have hState := actual_body_mask_product_weighted_energy_tendsto_zero m c hm hmU hc hSub u hu hu₂
  have hState' : Tendsto (fun k => ∫ X, (U k X-C*u X)^2) atTop (𝓝 0) := by
    simpa only [C,U,sub_mul] using hState
  refine ⟨hState',?_⟩
  have hBack (p : PhysicalAxis d n) :
      Tendsto (fun k => ∫ X, (literalForwardQuotient (-latticeCoordinateDirection p.1 p.2) u k X+
        q p X)^2) atTop (𝓝 0) := by
    let v := latticeCoordinateDirection p.1 p.2
    have hS := physical_coordinate_shift_from_actual_weak p u (q p) hu (hq p).1 hu₂ (hq p).2.1 (hq p).2.2
    have h := literal_strong_real_directional_quotient (-v) u (fun X => -q p X) hu (hq p).1.neg
      hu₂ (by simpa only [neg_sq] using (hq p).2.1) hT (literal_compact_tests_dense_configuration d n)
      (literal_weak_neg_axis (hq p).2.2)
      (fun s _ => by simpa only [v,smul_neg,neg_smul,neg_sq] using hS (-s))
    simpa only [v,sub_neg_eq_add] using h
  have hEach (k : ℕ) (p : PhysicalAxis d n) :=
    literal_product_mask_weak_kinetic_bound ψ hI hPerm a hρ u (fun X => -q p X) hu (hq p).1.neg
      (by simpa only [neg_sq] using (hq p).2.1) hU (m k) (hm k) (hmU k) p.1 p.2 C hC
      (by simpa only [sub_neg_eq_add] using hBack p) (L k p) (K k p) (hL k p) (hBound k p)
  choose r hrM hr₂ hrW hrK using hEach
  let q' (k : ℕ) (p : PhysicalAxis d n) (X : PhysicalConfig d n) := r k p X+C*q p X
  let huL := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
  let hqL (p : PhysicalAxis d n) := (memLp_two_iff_integrable_sq (hq p).1.aestronglyMeasurable).mpr (hq p).2.1
  let hrL (k : ℕ) (p : PhysicalAxis d n) := (memLp_two_iff_integrable_sq (hrM k p).aestronglyMeasurable).mpr (hr₂ k p)
  refine ⟨q',fun k p => ?_,?_⟩
  · refine ⟨(hrM k p).add (measurable_const.mul (hq p).1),
      ((hrL k p).add ((hqL p).const_smul C)).integrable_sq,?_⟩
    have hDM : Measurable (D k) :=
      (((actualBodyMaskProduct_measurable (m k) (hm k)).sub measurable_const).mul hu)
    have hDL : MemLp (D k) 2 volume := by
      apply (memLp_two_iff_integrable_sq hDM.aestronglyMeasurable).mpr
      apply hu₂.mono' (hDM.pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := actualBodyMaskProduct_in_unit (m k) (hmU k) X
        have hB : |actualBodyMaskProduct (m k) X-C|≤1 := by
          apply abs_le.mpr
          constructor <;> linarith only [hb.1,hb.2,hC.1,hC.2]
        change ((actualBodyMaskProduct (m k) X-C)*u X)^2 ≤ u X^2
        rw [mul_pow]
        have hSQ : (actualBodyMaskProduct (m k) X-C)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hB
        exact (mul_le_mul_of_nonneg_right hSQ (sq_nonneg _)).trans_eq (one_mul _)
    have hA := literal_weak_test_affine_combination (latticeCoordinateDirection p.1 p.2)
      (D k) u (r k p) (q p) hDL huL (hrL k p) (hqL p) 1 C (hrW k p) (hq p).2.2
    simp only [one_mul] at hA
    have hId : (fun X => D k X+C*u X) = U k := by
      funext X
      unfold D U
      ring
    rw [hId] at hA
    exact hA
  · intro p
    have hS := actual_body_mask_product_weighted_energy_tendsto_zero m c hm hmU hc hSub
      (q p) (hq p).1 (hq p).2.1
    have hU := ((hS.add ((hK p).div_const ((n+1:ℕ):ℝ))).const_mul (2:ℝ))
    have hZero : Tendsto (fun k => ∫ X, (r k p X)^2) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ (by
        simpa only [C,zero_div,add_zero,mul_zero] using hU)
      intro k
      simpa only [C,mul_neg,neg_sq] using hrK k p
    simpa only [q',C,add_sub_cancel_right] using hZero

end FermionicRecovery
