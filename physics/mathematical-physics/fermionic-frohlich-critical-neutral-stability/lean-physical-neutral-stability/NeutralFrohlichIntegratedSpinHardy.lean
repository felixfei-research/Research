import NeutralFrohlichFiniteBernoulliNearestLabel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
The actual integral and finite-label averaging step of §5.1. The
configuration-dependent weight W is the reciprocal squared distance
kernel at each configuration. We keep the conditional shifted probe
Hardy/Lieb–Thirring energy inequality explicit, and derive a uniform
constant for the all-spin nearest-neighbor Hardy inequality. It is not
the spinless theorem and need not exclude a closest label of another spin.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

namespace NeutralFrohlichSplit

private theorem uniformMean_sub {β : Type*} [Fintype β] (f g : β → ℝ) :
    uniformMean (fun z => f z - g z) = uniformMean f - uniformMean g := by
  simp only [uniformMean, Finset.sum_sub_distrib, sub_div]

private theorem uniformMean_mul_left {β : Type*} [Fintype β] (r : ℝ) (f : β → ℝ) :
    uniformMean (fun z => r * f z) = r * uniformMean f := by
  simp only [mul_comm r, uniformMean_mul_right]

private theorem integrable_uniformMean {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    (μ : Measure Ω) (f : β → Ω → ℝ) (hI : ∀ j, Integrable (f j) μ) :
    Integrable (fun X => uniformMean (fun j => f j X)) μ := by
  have hS : Integrable (fun X => ∑ j, f j X) μ :=
    integrable_finset_sum Finset.univ (fun j _ => hI j)
  simpa only [uniformMean, div_eq_mul_inv] using hS.mul_const (Fintype.card β : ℝ)⁻¹

private theorem uniformMean_integral {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    (μ : Measure Ω) (f : β → Ω → ℝ) (hI : ∀ j, Integrable (f j) μ) :
    uniformMean (fun j => ∫ X, f j X ∂μ) = ∫ X, uniformMean (fun j => f j X) ∂μ := by
  calc
    _ = (∫ X, ∑ j, f j X ∂μ) / (Fintype.card β : ℝ) := by
      rw [uniformMean, integral_finset_sum Finset.univ (fun j _ => hI j)]
    _ = _ := by simp only [uniformMean, div_eq_mul_inv, integral_mul_const]

def splitStrength (C q bStar : ℝ) : ℝ := min bStar (min 1 (1 / (1 + 4 * C * q)))
def hardyConstant (C q bStar : ℝ) : ℝ := splitStrength C q bStar / 4

theorem splitStrength_pos {C q bStar : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hb : 0 < bStar) :
    0 < splitStrength C q bStar := by
  unfold splitStrength
  exact lt_min hb (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))

theorem hardyConstant_pos {C q bStar : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hb : 0 < bStar) :
    0 < hardyConstant C q bStar := div_pos (splitStrength_pos hC hq hb) (by norm_num)

private theorem anchor_error_small {C q bStar : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hb : 0 < bStar) :
    (C * q * (splitStrength C q bStar) ^ (5 / 2 : ℝ)) / 2 ≤ splitStrength C q bStar / 8 := by
  let b := splitStrength C q bStar
  have hbPos : 0 < b := splitStrength_pos hC hq hb
  have hbOne : b ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hbSmall : b ≤ 1 / (1 + 4 * C * q) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hden : 0 < 1 + 4 * C * q := by positivity
  have hCb : C * q * b ≤ 1 / 4 := by
    calc
      _ ≤ C * q * (1 / (1 + 4 * C * q)) :=
        mul_le_mul_of_nonneg_left hbSmall (mul_nonneg hC hq)
      _ = (C * q) / (1 + 4 * C * q) := by ring
      _ ≤ _ := by apply (div_le_iff₀ hden).2; linarith
  have hbPow : b ^ (5 / 2 : ℝ) ≤ b ^ (2 : ℕ) := by
    have h : b ^ (5 / 2 : ℝ) ≤ b ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbPos hbOne (by norm_num)
    simpa only [Real.rpow_natCast] using h
  change (C * q * b ^ (5 / 2 : ℝ)) / 2 ≤ b / 8
  calc
    _ ≤ (C * q * b ^ (2 : ℕ)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbPow (mul_nonneg hC hq)) (by norm_num)
    _ = (C * q * b) * b / 2 := by ring
    _ ≤ (1 / 4 : ℝ) * b / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hbPos.le) (by norm_num)
    _ = _ := by ring

/-- The all-spin Hardy order in original equation (5.1) from the integrated
conditional probe inequality of (5.2). The finite label coins and
nearest-label event comparison are derived, not hypotheses. The constant
depends on C, the allowed cutoff bStar, and q, but not the number of labels,
the configurations or the wavefunction. -/
theorem integrated_all_spin_nearest_neighbor_hardy
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (W : Ω → ι → ι → ℝ≥0) (T : ι → ℝ) (C q bStar : ℝ)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hb : 0 < bStar)
    (hP : ∀ σ : Mask ι, Integrable (fun X => probePenalty (W X) σ) μ)
    (hA : ∀ σ : Mask ι, Integrable (fun X => anchorPenalty (W X) σ) μ)
    (hFull : Integrable (fun X => totalPenalty (W X)) μ)
    (hConditional : ∀ b : ℝ, 0 < b → b ≤ bStar → ∀ σ : Mask ι,
      b * (∫ X, probePenalty (W X) σ ∂μ) -
        C * q * b ^ (5 / 2 : ℝ) * (∫ X, anchorPenalty (W X) σ ∂μ) ≤ probeKinetic T σ) :
    hardyConstant C q bStar * (∫ X, totalPenalty (W X) ∂μ) ≤ ∑ i, T i := by
  let b : ℝ := splitStrength C q bStar
  have hbpos : 0 < b := splitStrength_pos hC hq hb
  have hbStar : b ≤ bStar := min_le_left _ _
  let E : ℝ := C * q * b ^ (5 / 2 : ℝ)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC hq) (Real.rpow_nonneg hbpos.le _)
  let Tot : ℝ := ∫ X, totalPenalty (W X) ∂μ
  have hTot : 0 ≤ Tot :=
    integral_nonneg (fun X => Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _))
  let P : ℝ := uniformMean (fun σ : Mask ι => ∫ X, probePenalty (W X) σ ∂μ)
  let A : ℝ := uniformMean (fun σ : Mask ι => ∫ X, anchorPenalty (W X) σ ∂μ)
  have hMeanP : (1 / 4 : ℝ) * Tot ≤ P := by
    change (1 / 4 : ℝ) * (∫ X, totalPenalty (W X) ∂μ) ≤
      uniformMean (fun σ : Mask ι => ∫ X, probePenalty (W X) σ ∂μ)
    rw [uniformMean_integral μ (fun σ X => probePenalty (W X) σ) hP, ← integral_const_mul]
    exact integral_mono (hFull.const_mul _) (integrable_uniformMean μ _ hP)
      (fun X => uniformMean_probePenalty_ge_quarter (W X))
  have hMeanA : A ≤ (1 / 2 : ℝ) * Tot := by
    change uniformMean (fun σ : Mask ι => ∫ X, anchorPenalty (W X) σ ∂μ) ≤
      (1 / 2 : ℝ) * (∫ X, totalPenalty (W X) ∂μ)
    rw [uniformMean_integral μ (fun σ X => anchorPenalty (W X) σ) hA, ← integral_const_mul]
    exact integral_mono (integrable_uniformMean μ _ hA) (hFull.const_mul _)
      (fun X => uniformMean_anchorPenalty_le_half (W X))
  have hAvgRaw := uniformMean_mono (hConditional b hbpos hbStar)
  change uniformMean (fun σ : Mask ι => b * (∫ X, probePenalty (W X) σ ∂μ) -
      E * (∫ X, anchorPenalty (W X) σ ∂μ)) ≤ uniformMean (probeKinetic T) at hAvgRaw
  rw [uniformMean_sub, uniformMean_mul_left, uniformMean_mul_left, uniformMean_probeKinetic] at hAvgRaw
  have hAvg : b * P - E * A ≤ (1 / 2 : ℝ) * ∑ i, T i := hAvgRaw
  have hErr : E / 2 ≤ b / 8 := anchor_error_small hC hq hb
  have hMix : (b / 8) * Tot ≤ b * P - E * A := by
    calc
      _ ≤ (b / 4 - E / 2) * Tot :=
        mul_le_mul_of_nonneg_right (by linarith) hTot
      _ = b * ((1 / 4 : ℝ) * Tot) - E * ((1 / 2 : ℝ) * Tot) := by ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hMeanP hbpos.le)
        (mul_le_mul_of_nonneg_left hMeanA hE)
  change (b / 4) * Tot ≤ ∑ i, T i
  calc
    _ = 2 * ((b / 8) * Tot) := by ring
    _ ≤ 2 * (b * P - E * A) := mul_le_mul_of_nonneg_left hMix zero_le_two
    _ ≤ 2 * ((1 / 2 : ℝ) * ∑ i, T i) := mul_le_mul_of_nonneg_left hAvg zero_le_two
    _ = _ := by ring

end NeutralFrohlichSplit

#print axioms NeutralFrohlichSplit.integrated_all_spin_nearest_neighbor_hardy
