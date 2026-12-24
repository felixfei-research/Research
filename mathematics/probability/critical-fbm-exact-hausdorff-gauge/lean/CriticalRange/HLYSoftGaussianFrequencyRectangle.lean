import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Jensen rectangle used by the positive Fourier soft-slab argument.
The measure is the actual finite product of normalized restricted Lebesgue
measures, and its second moments are proved below. This file neither assumes
a Gaussian correlation inequality nor asserts the Fourier inversion bridge. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange
noncomputable section

def hlySoftFrequencyInterval (s : ℝ) : Set ℝ := Ioc (-(s⁻¹)) (s⁻¹)

def hlySoftFrequencyProbability (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (s/2) • (volume : Measure ℝ).restrict (hlySoftFrequencyInterval s)

theorem hly_soft_frequency_probability {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (hlySoftFrequencyProbability s) := by
  constructor
  have he : s/2*(s⁻¹ - (-(s⁻¹))) = 1 := by
    field_simp [hs.ne'] <;> ring
  rw [hlySoftFrequencyProbability, Measure.smul_apply, Measure.restrict_apply_univ,
    hlySoftFrequencyInterval, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (show 0 ≤ s/2 by linarith), he, ENNReal.ofReal_one]

private theorem hly_soft_frequency_pow_integrable (s : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (hlySoftFrequencyProbability s) := by
  have h : IntervalIntegrable (fun x : ℝ => x^n) volume (-(s⁻¹)) (s⁻¹) :=
    (continuous_id.pow n).intervalIntegrable _ _
  exact h.1.smul_measure ENNReal.ofReal_ne_top

theorem hly_soft_frequency_first {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, x ∂(hlySoftFrequencyProbability s)) = 0 := by
  have hi : -(s⁻¹) ≤ s⁻¹ := by linarith [inv_nonneg.mpr hs.le]
  rw [hlySoftFrequencyProbability, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ s/2 by linarith), smul_eq_mul,
    hlySoftFrequencyInterval, ← intervalIntegral.integral_of_le hi, _root_.integral_id]
  ring

theorem hly_soft_frequency_second {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, x^2 ∂(hlySoftFrequencyProbability s)) = 1/(3*s^2) := by
  have hi : -(s⁻¹) ≤ s⁻¹ := by linarith [inv_nonneg.mpr hs.le]
  rw [hlySoftFrequencyProbability, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ s/2 by linarith), smul_eq_mul,
    hlySoftFrequencyInterval, ← intervalIntegral.integral_of_le hi, _root_.integral_pow]
  norm_num <;> field_simp [hs.ne'] <;> ring

def hlySoftFrequencyProduct {ι : Type*} [Fintype ι] (σ : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i => hlySoftFrequencyProbability (σ i))

def hlySoftFrequencyRectangle {ι : Type*} (σ : ι → ℝ) : Set (ι → ℝ) :=
  univ.pi (fun i => hlySoftFrequencyInterval (σ i))

private theorem hly_soft_frequency_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (i j : ι) :
    Integrable (fun u : ι → ℝ => u i * u j) (hlySoftFrequencyProduct σ) ∧
    (∫ u : ι → ℝ, u i * u j ∂(hlySoftFrequencyProduct σ)) =
      if i = j then 1/(3*(σ i)^2) else 0 := by
  let μ : ι → Measure ℝ := fun k => hlySoftFrequencyProbability (σ k)
  letI : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k => hly_soft_frequency_probability (hσ k)
  let g : ι → ℝ → ℝ := fun k x =>
    (if k = i then x else 1) * (if k = j then x else 1)
  have hg (k : ι) : Integrable (g k) (μ k) := by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · simpa only [g, μ, if_pos hki, if_pos hkj, pow_two] using
        hly_soft_frequency_pow_integrable (σ k) 2
    · simpa only [g, μ, if_pos hki, if_neg hkj, mul_one, pow_one] using
        hly_soft_frequency_pow_integrable (σ k) 1
    · simpa only [g, μ, if_neg hki, if_pos hkj, one_mul, pow_one] using
        hly_soft_frequency_pow_integrable (σ k) 1
    · simpa only [g, if_neg hki, if_neg hkj, mul_one] using
        (integrable_const (μ := μ k) (1 : ℝ))
  have hprod (u : ι → ℝ) : (∏ k, g k (u k)) = u i * u j := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  change Integrable (fun u : ι → ℝ => u i * u j) (Measure.pi μ) ∧
    (∫ u : ι → ℝ, u i * u j ∂(Measure.pi μ)) = if i = j then 1/(3*(σ i)^2) else 0
  refine ⟨(Integrable.fintype_prod (μ := μ) (f := g) hg).congr (ae_of_all _ hprod), ?_⟩
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hz : AEStronglyMeasurable (fun x : ℝ => x^2) (μ i) :=
      (hly_soft_frequency_pow_integrable (σ i) 2).aestronglyMeasurable
    calc
      (∫ u : ι → ℝ, u i * u i ∂(Measure.pi μ)) =
          ∫ u : ι → ℝ, (u i)^2 ∂(Measure.pi μ) := by simp only [pow_two]
      _ = ∫ x : ℝ, x^2 ∂(μ i) := integral_comp_eval (μ := μ) (i := i) hz
      _ = 1/(3*(σ i)^2) := hly_soft_frequency_second (hσ i)
  · rw [if_neg hij]
    have hz : (∫ x : ℝ, g i x ∂(μ i)) = 0 := by
      simpa only [g, μ, if_pos rfl, if_neg hij, mul_one] using
        hly_soft_frequency_first (hσ i)
    calc
      (∫ u : ι → ℝ, u i * u j ∂(Measure.pi μ)) =
          ∫ u : ι → ℝ, (∏ k, g k (u k)) ∂(Measure.pi μ) :=
        integral_congr_ae (ae_of_all _ fun u => (hprod u).symm)
      _ = ∏ k, ∫ x : ℝ, g k x ∂(μ k) := integral_fintype_prod_eq_prod (μ := μ) g
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz

def hlySoftGaussianQuadratic {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * (u i * u j)

private theorem hly_soft_exp_jensen_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf₀ : ∀ᵐ u ∂μ, f u ≤ 0) :
    Real.exp (∫ u, f u ∂μ) ≤ ∫ u, Real.exp (f u) ∂μ := by
  let m : ℝ := ∫ u, f u ∂μ
  have hc (c : ℝ) : (∫ _ : Ω, c ∂μ) = c := by
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hlin : Integrable (fun u => (1 : ℝ) + (f u - m)) μ :=
    (integrable_const 1).add (hf.sub (integrable_const m))
  have he : Integrable (fun u => Real.exp (f u)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (hf₀.mono fun u hu => by
        rw [Real.norm_of_nonneg (Real.exp_pos (f u)).le]
        exact (Real.exp_monotone hu).trans_eq Real.exp_zero)
  have hlinInt : (∫ u, Real.exp m * (1 + (f u - m)) ∂μ) = Real.exp m := by
    have hadd :
        (∫ u : Ω, (1 : ℝ) + (f u - m) ∂μ) =
          (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ u : Ω, f u - m ∂μ) :=
      integral_add (integrable_const 1)
        (show Integrable (fun u : Ω => f u - m) μ from hf.sub (integrable_const m))
    have hsub : (∫ u : Ω, f u - m ∂μ) =
        (∫ u : Ω, f u ∂μ) - (∫ _ : Ω, m ∂μ) :=
      integral_sub hf (integrable_const m)
    rw [integral_const_mul, hadd, hsub, hc 1, hc m]
    change Real.exp m * (1 + (m-m)) = Real.exp m
    simp only [sub_self, add_zero, mul_one]
  calc
    Real.exp (∫ u, f u ∂μ) = Real.exp m := rfl
    _ = ∫ u, Real.exp m * (1 + (f u - m)) ∂μ := hlinInt.symm
    _ ≤ ∫ u, Real.exp (f u) ∂μ := by
      apply integral_mono (hlin.const_mul (Real.exp m)) he
      intro u
      calc
        Real.exp m * (1 + (f u - m)) ≤ Real.exp m * Real.exp (f u - m) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [add_comm] using Real.add_one_le_exp (f u - m)) (Real.exp_pos _).le
        _ = Real.exp (f u) := by
          have hm : m + (f u - m) = f u := by ring
          rw [← Real.exp_add, hm]

theorem hly_soft_gaussian_frequency_probability_jensen {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (Q : ι → ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (hdiag : ∀ i, Q i i = (σ i)^2)
    (hpsd : ∀ u, 0 ≤ hlySoftGaussianQuadratic Q u) :
    Real.exp (-(Fintype.card ι : ℝ)/6) ≤
      ∫ u : ι → ℝ, Real.exp (-(hlySoftGaussianQuadratic Q u)/2) ∂(hlySoftFrequencyProduct σ) := by
  classical
  let μ : Measure (ι → ℝ) := hlySoftFrequencyProduct σ
  letI : ∀ i, IsProbabilityMeasure (hlySoftFrequencyProbability (σ i)) :=
    fun i => hly_soft_frequency_probability (hσ i)
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun i => hlySoftFrequencyProbability (σ i)))
    infer_instance
  have hp (i j : ι) : Integrable (fun u : ι → ℝ => Q i j * (u i * u j)) μ :=
    ((hly_soft_frequency_pair σ hσ i j).1).const_mul (Q i j)
  have hrow (i : ι) :
      Integrable (fun u : ι → ℝ => ∑ j, Q i j * (u i * u j)) μ :=
    integrable_finset_sum _ (fun j _ => hp i j)
  have hQ : Integrable (hlySoftGaussianQuadratic Q) μ :=
    integrable_finset_sum _ (fun i _ => hrow i)
  have hMean : (∫ u : ι → ℝ, hlySoftGaussianQuadratic Q u ∂μ) =
      (Fintype.card ι : ℝ)/3 := by
    unfold hlySoftGaussianQuadratic
    rw [integral_finset_sum _ (fun i _ => hrow i)]
    calc
      (∑ i, ∫ u : ι → ℝ, ∑ j, Q i j * (u i * u j) ∂μ) =
          ∑ i : ι, (1/3 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [integral_finset_sum _ (fun j _ => hp i j)]
        calc
          (∑ j, ∫ u : ι → ℝ, Q i j * (u i * u j) ∂μ) =
              ∑ j, if j = i then Q i i * (1/(3*(σ i)^2)) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [integral_const_mul, (hly_soft_frequency_pair σ hσ i j).2]
            by_cases hij : i = j
            · subst j
              simp only [if_pos True.intro]
            · simp only [if_neg hij, if_neg (Ne.symm hij), mul_zero]
          _ = Q i i * (1/(3*(σ i)^2)) := by
            rw [Fintype.sum_ite_eq']
          _ = 1/3 := by
            rw [hdiag i]
            field_simp [(hσ i).ne'] <;> ring
      _ = (Fintype.card ι : ℝ)/3 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, one_mul]
  have hInt : Integrable (fun u : ι → ℝ => -(hlySoftGaussianQuadratic Q u)/2) μ :=
    hQ.neg.div_const 2
  have hMean' : (∫ u : ι → ℝ, -(hlySoftGaussianQuadratic Q u)/2 ∂μ) =
      -(Fintype.card ι : ℝ)/6 := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_neg, hMean]
    ring
  have hle : ∀ᵐ u ∂μ, -(hlySoftGaussianQuadratic Q u)/2 ≤ 0 :=
    ae_of_all _ fun u => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpsd u)) (by norm_num)
  have h := hly_soft_exp_jensen_nonpos μ hInt hle
  rwa [hMean'] at h

theorem hly_soft_frequency_product_eq_rectangle {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) :
    hlySoftFrequencyProduct σ =
      (∏ i, ENNReal.ofReal (σ i/2)) •
        (Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (hlySoftFrequencyRectangle σ) := by
  let μ : ι → Measure ℝ := fun i => hlySoftFrequencyProbability (σ i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => hly_soft_frequency_probability (hσ i)
  change Measure.pi μ = _
  apply Measure.pi_eq
  intro s hs
  have hs' : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  have hrect : univ.pi s ∩ hlySoftFrequencyRectangle σ =
      univ.pi (fun i => s i ∩ hlySoftFrequencyInterval (σ i)) := by
    ext u
    simp only [hlySoftFrequencyRectangle, Set.mem_inter_iff, Set.mem_pi]
    exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  rw [Measure.smul_apply, Measure.restrict_apply hs', hrect, Measure.pi_pi, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [show μ i = ENNReal.ofReal (σ i/2) •
      (volume : Measure ℝ).restrict (hlySoftFrequencyInterval (σ i)) from rfl,
    Measure.smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]

/-- Literal Lebesgue rectangle lower bound, with denominator the reciprocal
rectangle volume. The input is a real PSD quadratic form and its actual
diagonal, not a lower bound on the exponential integral. -/
theorem hly_soft_gaussian_frequency_rectangle_jensen {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (Q : ι → ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (hdiag : ∀ i, Q i i = (σ i)^2)
    (hpsd : ∀ u, 0 ≤ hlySoftGaussianQuadratic Q u) :
    Real.exp (-(Fintype.card ι : ℝ)/6) / (∏ i, σ i/2) ≤
      ∫ u in hlySoftFrequencyRectangle σ, Real.exp (-(hlySoftGaussianQuadratic Q u)/2)
        ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))) := by
  have hp : 0 < ∏ i, σ i/2 := Finset.prod_pos fun i _ => div_pos (hσ i) (by norm_num)
  have hc : (∏ i, ENNReal.ofReal (σ i/2)).toReal = ∏ i, σ i/2 := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (div_nonneg (hσ i).le (by norm_num))
  have h := hly_soft_gaussian_frequency_probability_jensen σ Q hσ hdiag hpsd
  rw [hly_soft_frequency_product_eq_rectangle σ hσ, integral_smul_measure, hc, smul_eq_mul] at h
  exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h)

end
end CriticalRange
