import FermionicRecovery.WeightedActualQuotients
import FermionicRecovery.LiteralWeightedBodyMarginal

/-!
# True weak kinetic control for one product of scalar masks

Only one factor changes under an actual particle-coordinate translation.
The change is charged to the real one-body marginal of the original
spinless state. The other error is the literal weighted derivative of
the base state, handled with backward-quotient convergence. No
derivative of a quotient mask by itself is presumed.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1250000

variable {d n : ℕ}

noncomputable def actualBodyMaskProduct
    (m : Fin (n+1) → PhysicalPoint d → ℝ) (X : PhysicalConfig d n) : ℝ :=
  ∏ l, m l (X l)

theorem actualBodyMaskProduct_measurable
    (m : Fin (n+1) → PhysicalPoint d → ℝ) (hm : ∀ l, Measurable (m l)) :
    Measurable (actualBodyMaskProduct m) :=
  Finset.measurable_prod _ (fun l _ => (hm l).comp (measurable_pi_apply l))

theorem actualBodyMaskProduct_in_unit
    (m : Fin (n+1) → PhysicalPoint d → ℝ) (hm : ∀ l x, m l x ∈ Icc 0 1)
    (X : PhysicalConfig d n) :
    actualBodyMaskProduct m X ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun l _ => (hm l _).1),
    Finset.prod_le_one (fun l _ => (hm l _).1) (fun l _ => (hm l _).2)⟩

theorem actual_labeled_mask_quotient_split
    (m : Fin (n+1) → PhysicalPoint d → ℝ) (j : Fin (n+1)) (i : Fin (d+1))
    (k : ℕ) (X : PhysicalConfig d n) :
    literalForwardQuotient (latticeCoordinateDirection j i) (actualBodyMaskProduct m) k X =
      (∏ l ∈ Finset.univ.erase j, m l (X l))*
        literalForwardQuotient (EuclideanSpace.single i (1:ℝ)) (m j) k (X j) := by
  let h := positiveShiftStep k
  let Y := X+h • latticeCoordinateDirection j i
  have hS (l : Fin (n+1)) (hl : l ∈ Finset.univ.erase j) : Y l = X l := by
    change (X+h • latticeCoordinateDirection j i) l = X l
    rw [latticeCoordinateDirection_component,if_neg (Finset.ne_of_mem_erase hl)]
  have hEq : (∏ l ∈ Finset.univ.erase j, m l (Y l)) =
      ∏ l ∈ Finset.univ.erase j, m l (X l) :=
    Finset.prod_congr rfl (fun l hl => congrArg (m l) (hS l hl))
  have hj : Y j = X j + h • EuclideanSpace.single i (1:ℝ) := by
    simp only [Y,Pi.add_apply,Pi.smul_apply,latticeCoordinateDirection,Pi.single_eq_same]
  change (actualBodyMaskProduct m Y-actualBodyMaskProduct m X)/h = _
  unfold actualBodyMaskProduct
  rw [← Finset.mul_prod_erase Finset.univ (fun l => m l (Y l)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l => m l (X l)) (Finset.mem_univ j),hEq,hj]
  unfold literalForwardQuotient
  change _ = (∏ l ∈ Finset.univ.erase j, m l (X l))*
    ((m j (X j+h • EuclideanSpace.single i (1:ℝ))-m j (X j))/h)
  ring

theorem literal_product_mask_weak_kinetic_bound
    (ψ : PhysicalConfig d n → ℂ) (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (a : PhysicalPoint d → ℝ) (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (u q : PhysicalConfig d n → ℝ) (hu : Measurable u) (hq : Measurable q)
    (hq₂ : Integrable (fun X => q X^2) volume)
    (hU : ∀ X, (u X)^2 ≤ complexConfigurationProbability ψ X)
    (m : Fin (n+1) → PhysicalPoint d → ℝ)
    (hm : ∀ l, Measurable (m l)) (hmU : ∀ l x, m l x∈Icc 0 1)
    (j : Fin (n+1)) (i : Fin (d+1)) (c : ℝ) (hc : c∈Icc 0 1)
    (hStrong : Tendsto
      (fun k => ∫ X, (literalForwardQuotient (-latticeCoordinateDirection j i) u k X-q X)^2)
      atTop (𝓝 0))
    (L : ℕ → ℝ) (K : ℝ) (hL : Tendsto L atTop (𝓝 K))
    (hBound : ∀ᶠ k in atTop,
      (∫ x, (literalForwardQuotient (EuclideanSpace.single i (1:ℝ)) (m j) k x*a x)^2) ≤ L k) :
    ∃ r : PhysicalConfig d n → ℝ, Measurable r ∧ Integrable (fun X => r X^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection j i)
        (fun X => (actualBodyMaskProduct m X-c)*u X) r ∧
      (∫ X, r X^2) ≤
        2*((∫ X, ((actualBodyMaskProduct m X-c)*q X)^2)+K/((n+1:ℕ):ℝ)) := by
  let v := latticeCoordinateDirection j i
  let w (X : PhysicalConfig d n) := actualBodyMaskProduct m X-c
  let D (X : PhysicalConfig d n) := w X*u X
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hTr (Y : PhysicalConfig d n) : MeasurePreserving (fun X : PhysicalConfig d n => X+Y) volume volume :=
    physicalConfiguration_translation_preserving Y
  have hUM : Integrable (fun X => u X^2) volume := by
    apply hI.mono' (hu.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hU X
  have hWM : Measurable w := (actualBodyMaskProduct_measurable m hm).sub measurable_const
  have hW (X : PhysicalConfig d n) : |w X| ≤ 1 := by
    have hProd := actualBodyMaskProduct_in_unit m hmU X
    apply abs_le.mpr
    change -1 ≤ actualBodyMaskProduct m X-c ∧ actualBodyMaskProduct m X-c ≤ 1
    constructor <;> linarith only [hProd.1,hProd.2,hc.1,hc.2]
  have hDM : Measurable D := hWM.mul hu
  have hD₂ : Integrable (fun X => D X^2) volume := by
    apply hUM.mono' (hDM.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (w X*u X)^2 ≤ (u X)^2
      rw [mul_pow]
      have hS : (w X)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg (w X)) zero_le_one).mpr (hW X)
      exact (mul_le_mul_of_nonneg_right hS (sq_nonneg _)).trans_eq (one_mul _)
  let F (k : ℕ) (X : PhysicalConfig d n) :=
    w (X+positiveShiftStep k • v)*literalForwardQuotient v u k X
  let M (k : ℕ) := literalForwardQuotient (EuclideanSpace.single i (1:ℝ)) (m j) k
  let E (k : ℕ) := 2*((∫ X, (F k X)^2)+L k/N)
  have hFConv : Tendsto (fun k => ∫ X, (F k X)^2) atTop (𝓝 (∫ X, (w X*q X)^2)) := by
    have h := literal_weighted_energy_convergence_of_strong_real_squares w hWM hW
      (literalForwardQuotient (-v) u) q (literalForwardQuotient_measurable (-v) u hu)
      hq (fun k => (literalForwardQuotient_memLp (-v) u hu hUM hTr k).integrable_sq)
      hq₂ hStrong
    exact h.congr (fun k => (literal_weighted_quotient_translation v w u k hTr).symm)
  have hE := (hFConv.add (hL.div_const N)).const_mul (2:ℝ)
  have hMF (k : ℕ) : Measurable (M k) := literalForwardQuotient_measurable _ _ (hm j) k
  have hMW (k : ℕ) (x : PhysicalPoint d) : |M k x| ≤ 1/positiveShiftStep k := by
    let h := positiveShiftStep k
    change |(m j (x+h • EuclideanSpace.single i (1:ℝ))-m j x)/h| ≤ 1/h
    rw [abs_div,abs_of_nonneg (positiveShiftStep_pos k).le]
    apply div_le_div_of_nonneg_right _ (positiveShiftStep_pos k).le
    apply abs_le.mpr
    have hA := hmU j (x+h • EuclideanSpace.single i (1:ℝ))
    have hB := hmU j x
    constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2]
  have hSh : ∀ᶠ k in atTop, (∫ X, (literalForwardQuotient v D k X)^2) ≤ E k := by
    filter_upwards [hBound] with k hk
    obtain ⟨hM₂,hMb⟩ := literal_weighted_masked_real_square_le ψ hI hPerm a hρ u hu hU j
      (M k) (hMF k) (1/positiveShiftStep k) (hMW k)
    have hF₂ : Integrable (fun X => (F k X)^2) volume := by
      have hQ := (literalForwardQuotient_memLp v u hu hUM hTr k).integrable_sq
      apply hQ.mono'
      · exact (((hWM.comp (measurable_id.add measurable_const)).mul
          (literalForwardQuotient_measurable v u hu k)).pow_const 2).aestronglyMeasurable
      · exact Eventually.of_forall fun X => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          change (w (X+positiveShiftStep k • v)*literalForwardQuotient v u k X)^2 ≤ _
          rw [mul_pow]
          have hS : (w (X+positiveShiftStep k • v))^2 ≤ 1 := by
            simpa only [sq_abs,one_pow] using
              (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hW (X+positiveShiftStep k • v))
          exact (mul_le_mul_of_nonneg_right hS (sq_nonneg _)).trans_eq (one_mul _)
    have hPt (X : PhysicalConfig d n) : (literalForwardQuotient v D k X)^2 ≤
        2*((F k X)^2+(M k (X j)*u X)^2) := by
      let Y := X+positiveShiftStep k • v
      let C := ∏ l ∈ Finset.univ.erase j, m l (X l)
      have hC : C∈Icc 0 1 :=
        ⟨Finset.prod_nonneg (fun l _ => (hmU l _).1),
          Finset.prod_le_one (fun l _ => (hmU l _).1) (fun l _ => (hmU l _).2)⟩
      have hId : literalForwardQuotient v D k X =
          F k X+literalForwardQuotient v (actualBodyMaskProduct m) k X*u X := by
        unfold D F w literalForwardQuotient
        ring
      rw [hId,actual_labeled_mask_quotient_split m j i k X]
      change (F k X+(C*M k (X j))*u X)^2 ≤ _
      have hCS : C^2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ hC.1 zero_le_one).mpr hC.2
      have hMul := mul_le_mul_of_nonneg_right hCS (sq_nonneg (M k (X j)*u X))
      have hRel : ((C*M k (X j))*u X)^2 ≤ (M k (X j)*u X)^2 := by
        rw [mul_assoc,mul_pow]
        exact hMul.trans_eq (one_mul _)
      nlinarith only [hRel,sq_nonneg (F k X-(C*M k (X j))*u X)]
    have hLarge : (∫ X, (literalForwardQuotient v D k X)^2) ≤
        2*((∫ X, (F k X)^2)+(∫ X, (M k (X j)*u X)^2)) := by
      rw [← integral_add hF₂ hM₂, ← integral_const_mul]
      exact integral_mono (literalForwardQuotient_memLp v D hDM hD₂ hTr k).integrable_sq
        ((hF₂.add hM₂).const_mul _) hPt
    exact hLarge.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hMb.trans (div_le_div_of_nonneg_right hk hN.le)) _) (by norm_num))
  exact actual_weak_derivative_from_asymptotic_quotient_bounds v D hDM hD₂ hTr E _ hE hSh

end FermionicRecovery
