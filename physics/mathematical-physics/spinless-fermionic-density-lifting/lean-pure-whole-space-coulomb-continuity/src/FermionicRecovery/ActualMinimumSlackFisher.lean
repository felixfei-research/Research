import FermionicRecovery.WeightedActualQuotients
import FermionicRecovery.ExactMinimumRatioMasks

/-!
# A genuine weak derivative of the literal scalar slack root

For positive ε the root d=b F((b-a)_+/b) is exact. Its error d-√ε b
has a tested weak derivative whose squared kinetic energy is controlled
by the true weak derivative difference and the actual ratio-weighted
b derivative. No supplied derivative of this possibly nonsmooth slack
or of either ratio enters the proof.
-/
open MeasureTheory Filter Set Function
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicReservoir
set_option maxHeartbeats 1350000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem actual_minimum_defect_ratio_measurable {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => minimumDefectRatio (a x) (b x)) :=
  ((ha.sub hb).max measurable_const).div ha

theorem literal_minimum_slack_error_weak_energy
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (v : X)
    (a b q e : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hq : Measurable q) (he : Measurable e)
    (hA : ∀ x, 0 ≤ a x) (hB : ∀ x, 0 ≤ b x)
    (ha₂ : Integrable (fun x => (a x)^2) μ) (hb₂ : Integrable (fun x => (b x)^2) μ)
    (hq₂ : Integrable (fun x => (q x)^2) μ) (he₂ : Integrable (fun x => (e x)^2) μ)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hBStrong : Tendsto (fun k => ∫ x, (literalForwardQuotient (-v) b k x-q x)^2 ∂μ) atTop (𝓝 0))
    (hEStrong : Tendsto (fun k => ∫ x, (literalForwardQuotient v (fun x => b x-a x) k x-e x)^2 ∂μ)
      atTop (𝓝 0)) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable (fun x => (g x)^2) μ ∧
      IsWeakDirectionalDerivative (μ := μ) v
        (fun x => minimumSlackRoot ε (a x) (b x)-√ε*b x) g ∧
      (∫ x, (g x)^2 ∂μ) ≤
        (2/ε)*(4*(∫ x, (minimumDefectRatio (b x) (a x)*q x)^2 ∂μ)+∫ x, (e x)^2 ∂μ) := by
  let s (x : X) := minimumDefectRatio (b x) (a x)
  let D (x : X) := minimumSlackRoot ε (a x) (b x)-√ε*b x
  have hSM : Measurable s := actual_minimum_defect_ratio_measurable hb ha
  have hs (x : X) : 0 ≤ s x ∧ s x ≤ 1 := literal_min_ratio_bounds (hB x) (hA x)
  have hS (x : X) : |s x|≤1 := by rw [abs_of_nonneg (hs x).1]; exact (hs x).2
  have hDM : Measurable D :=
    (hb.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_const.mul ((measurable_const.mul hSM).sub (hSM.pow_const 2)))))).sub
      (measurable_const.mul hb)
  have hdBound (x : X) : |D x| ≤ 2*b x := by
    have hMask := literal_minimum_mask_square_identities hε hε₁ (hA x) (hB x)
    have hD₀ : 0 ≤ minimumSlackRoot ε (a x) (b x) := hMask.2.2.2.2.2.2.1
    have hD₁ : minimumSlackRoot ε (a x) (b x) ≤ b x := hMask.2.2.2.2.2.2.2
    have hs₁ : √ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using hε₁⟩
    have hbnd : √ε*b x ≤ b x := mul_le_of_le_one_left (hB x) hs₁
    unfold D
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hD₀,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hB x))]
      linarith only [hD₁,hbnd])
  have hD₂ : Integrable (fun x => (D x)^2) μ := by
    apply (hb₂.const_mul (4:ℝ)).mono' (hDM.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hB x))).mpr (hdBound x)
      rw [sq_abs] at h
      exact h.trans_eq (by ring)
  let W (k : ℕ) (x : X) := s (x+positiveShiftStep k • v)*literalForwardQuotient v b k x
  let Q (k : ℕ) := literalForwardQuotient v (fun x => b x-a x) k
  let E (k : ℕ) := (2/ε)*(4*(∫ x, (W k x)^2 ∂μ)+∫ x, (Q k x)^2 ∂μ)
  have hWt : Tendsto (fun k => ∫ x, (W k x)^2 ∂μ) atTop
      (𝓝 (∫ x, (s x*q x)^2 ∂μ)) := by
    have h := literal_weighted_energy_convergence_of_strong_real_squares s hSM hS
      (literalForwardQuotient (-v) b) q (literalForwardQuotient_measurable (-v) b hb)
      hq (fun k => (literalForwardQuotient_memLp (-v) b hb hb₂ hTr k).integrable_sq)
      hq₂ hBStrong
    exact h.congr (fun k => (literal_weighted_quotient_translation v s b k hTr).symm)
  let hAL := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  let hBL := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr hb₂
  have hErr (k : ℕ) : MemLp (Q k) 2 μ := literalForwardQuotient_memLp v
    (fun x => b x-a x) (hb.sub ha) (hBL.sub hAL).integrable_sq hTr k
  have hEt : Tendsto (fun k => ∫ x, (Q k x)^2 ∂μ) atTop (𝓝 (∫ x, (e x)^2 ∂μ)) := by
    have heL := (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr he₂
    have hE := FermionicCompactness.strong_real_L2_from_actual_square_difference Q e hErr heL hEStrong
    simpa only [actual_realL2_norm_sq] using (hE.norm.pow 2)
  have hConv := ((hWt.const_mul (4:ℝ)).add hEt).const_mul (2/ε)
  have hQ (k : ℕ) :
      (∫ x, (literalForwardQuotient v D k x)^2 ∂μ) ≤ E k := by
    let h := positiveShiftStep k
    have hh : 0 < h := positiveShiftStep_pos k
    have hεr : 0 < √ε := Real.sqrt_pos.mpr hε
    have hWL : Integrable (fun x => (W k x)^2) μ := by
      have hℓ := literalForwardQuotient_memLp v b hb hb₂ hTr k
      have hMeas : Measurable (W k) :=
        (hSM.comp (measurable_id.add measurable_const)).mul (literalForwardQuotient_measurable v b hb k)
      apply hℓ.integrable_sq.mono' (hMeas.pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (s (x+h • v)*literalForwardQuotient v b k x)^2 ≤ _
        rw [mul_pow]
        have hsq := (sq_le_sq₀ (hs _).1 zero_le_one).mpr (hs (x+h • v)).2
        rw [one_pow] at hsq
        exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
    have hGL : Integrable (fun x => (2/ε)*(4*(W k x)^2+(Q k x)^2)) μ :=
      ((hWL.const_mul _).add (hErr k).integrable_sq).const_mul _
    have hPt (x : X) : (literalForwardQuotient v D k x)^2 ≤ (2/ε)*(4*(W k x)^2+(Q k x)^2) := by
      let y := x+h • v
      have hB := literal_slack_error_weighted_difference hε hε₁ (hA x) (hB x) (hA y) (hB y)
      have hEq : |literalForwardQuotient v D k x| ≤ (2*|W k x|+|Q k x|)/√ε := by
        change |(D y-D x)/h| ≤ _
        rw [abs_div,abs_of_nonneg hh.le]
        apply (div_le_iff₀ hh).mpr
        have heq : ((2*|W k x|+|Q k x|)/√ε)*h =
            ((2*s y)*|b y-b x|+|(b y-a y)-(b x-a x)|)/√ε := by
          change ((2*|s y*((b y-b x)/h)|+|((b y-a y)-(b x-a x))/h|)/√ε)*h = _
          rw [abs_mul,abs_div,abs_div,abs_of_nonneg (hs y).1,abs_of_nonneg hh.le]
          field_simp [hh.ne',hεr.ne'] <;> ring
        rw [heq]
        exact hB
      have hSq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hEq
      rw [sq_abs,div_pow,Real.sq_sqrt hε.le] at hSq
      have hSum : (2*|W k x|+|Q k x|)^2 ≤ 2*(4*(W k x)^2+(Q k x)^2) := by
        nlinarith only [sq_nonneg (2*|W k x|-|Q k x|),sq_abs (W k x),sq_abs (Q k x)]
      exact hSq.trans ((div_le_div_of_nonneg_right hSum hε.le).trans_eq (by ring))
    calc
      _ ≤ ∫ x, (2/ε)*(4*(W k x)^2+(Q k x)^2) ∂μ :=
        integral_mono (literalForwardQuotient_memLp v D hDM hD₂ hTr k).integrable_sq hGL hPt
      _ = E k := by rw [integral_const_mul,integral_add (hWL.const_mul _) (hErr k).integrable_sq,integral_const_mul]
  exact actual_weak_derivative_from_asymptotic_quotient_bounds v D hDM hD₂ hTr E _
    hConv (Eventually.of_forall hQ)

end FermionicRecovery
