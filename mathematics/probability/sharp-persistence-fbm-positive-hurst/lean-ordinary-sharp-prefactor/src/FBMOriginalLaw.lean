import FBMNormalSeries
import FBMElementaryCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact original-time jointly Gaussian realization from the independent
normal seed/basis. This file does not claim existence of a continuous version. -/

noncomputable section
set_option maxHeartbeats 450000

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def originalKernel (H : PositiveHurst) (t : ℝ) : WhiteChannels :=
  if 0 < t then (t ^ H.h) • aggregateX H (Real.log t) else 0

def originalCovariance (H : PositiveHurst) (u v : ℝ) : ℝ :=
  (u^(2*H.h) + v^(2*H.h) - |v-u|^(2*H.h))/2

theorem originalCovariance_comm (H : PositiveHurst) (u v : ℝ) :
    originalCovariance H u v = originalCovariance H v u := by
  unfold originalCovariance
  rw [abs_sub_comm v u, add_comm (u^(2*H.h)) (v^(2*H.h))]

theorem originalKernel_cov_of_pos_le (H : PositiveHurst) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) :
    ⟪originalKernel H u, originalKernel H v⟫_ℝ = originalCovariance H u v := by
  have hv := hu.trans_le huv
  let s := Real.log v - Real.log u
  have hs : 0 ≤ s := sub_nonneg.mpr (Real.log_le_log hu huv)
  have hExpo : Real.exp (-s) = u/v := by
    unfold s
    rw [neg_sub, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]
  have hSlow : (u ^ H.h) * (v ^ H.h) * Real.exp (-H.h*s) = u ^ (2*H.h) := by
    simp only [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, s]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hGrow : (u ^ H.h) * (v ^ H.h) * Real.exp (H.h*s) = v ^ (2*H.h) := by
    simp only [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, s]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hD : 0 ≤ 1 - u / v := sub_nonneg.mpr ((div_le_one hv).2 huv)
  have hComb : v^(2*H.h) * (1-u/v)^(2*H.h) = (v-u)^(2*H.h) := by
    rw [← Real.mul_rpow hv.le hD]
    congr 1
    field_simp [hv.ne']
  have hlog : |Real.log v - Real.log u| = s := abs_of_nonneg hs
  unfold originalKernel originalCovariance
  rw [if_pos hu, if_pos hv, real_inner_smul_left, real_inner_smul_right,
    lamperti_covariance_exact, hlog, abs_of_nonneg (sub_nonneg.mpr huv)]
  change u ^ H.h * (v ^ H.h * ((1/2 : ℝ) *
    (Real.exp (-H.h*s) + Real.exp (H.h*s)*(1-(1-Real.exp (-s))^(2*H.h))))) = _
  rw [hExpo]
  calc
    _ = ((u ^ H.h) * (v ^ H.h) * Real.exp (-H.h*s) +
          (u ^ H.h) * (v ^ H.h) * Real.exp (H.h*s) *
            (1-(1-u/v)^(2*H.h)))/2 := by ring
    _ = _ := by rw [hSlow, hGrow, mul_sub, mul_one, hComb, ← add_sub_assoc]

theorem originalKernel_cov (H : PositiveHurst) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ⟪originalKernel H u, originalKernel H v⟫_ℝ = originalCovariance H u v := by
  have hE : 2*H.h ≠ 0 := (mul_pos zero_lt_two H.hpos).ne'
  by_cases hu0 : u = 0
  · subst u
    simp [originalKernel, originalCovariance, Real.zero_rpow hE, abs_of_nonneg hv]
  by_cases hv0 : v = 0
  · subst v
    rw [real_inner_comm, originalCovariance_comm]
    simp [originalKernel, originalCovariance, Real.zero_rpow hE, abs_of_nonneg hu]
  rcases le_total u v with huv | hvu
  · exact originalKernel_cov_of_pos_le H (lt_of_le_of_ne hu (Ne.symm hu0)) huv
  · rw [real_inner_comm, originalCovariance_comm]
    exact originalKernel_cov_of_pos_le H (lt_of_le_of_ne hv (Ne.symm hv0)) hvu

theorem originalKernel_increment_sq (H : PositiveHurst) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖originalKernel H u - originalKernel H v‖^2 = |v-u|^(2*H.h) := by
  have hE : 2*H.h ≠ 0 := (mul_pos zero_lt_two H.hpos).ne'
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right]
  rw [originalKernel_cov H hu hu, originalKernel_cov H hu hv,
    originalKernel_cov H hv hu, originalKernel_cov H hv hv, originalCovariance_comm H v u]
  simp [originalCovariance, Real.zero_rpow hE]; ring

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def originalProcess (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (t : ℝ) : Lp ℝ 2 μ :=
  latentWhiteRealization μ G b (originalKernel H t)

theorem originalProcess_cov (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ⟪originalProcess μ G b H u, originalProcess μ G b H v⟫_ℝ = originalCovariance H u v := by
  unfold originalProcess
  rw [(latentWhiteRealization μ G b).inner_map_map, originalKernel_cov H hu hv]

theorem originalProcess_increment_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    μ.map (fun ω ↦ originalProcess μ G b H u ω - originalProcess μ G b H v ω) =
      gaussianReal 0 ⟨|v-u|^(2*H.h), Real.rpow_nonneg (abs_nonneg _) _⟩ := by
  let A := latentWhiteRealization μ G b
  have hEq : (A (originalKernel H u - originalKernel H v) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ originalProcess μ G b H u ω - originalProcess μ G b H v ω := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  rw [← Measure.map_congr hEq]
  have hL := latentWhite_law μ G b (originalKernel H u - originalKernel H v)
  simpa only [originalKernel_increment_sq H hu hv] using hL

/-- The actual original-time linear finite-dimensional Gaussian laws are
obtained from the independent scalar seed, not postulated. -/
theorem originalProcess_finite_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (t : J → ℝ) (c : J → ℝ) (s : Finset J) :
    μ.map (fun ω ↦ ∑ j ∈ s, c j * originalProcess μ G b H (t j) ω) =
      gaussianReal 0 ⟨‖∑ j ∈ s, c j • originalKernel H (t j)‖^2, sq_nonneg _⟩ := by
  classical
  let V : J → WhiteChannels := fun j ↦ originalKernel H (t j)
  let A := latentWhiteRealization μ G b
  have hsum (r : Finset J) : (A (∑ j ∈ r, c j • V j) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ j ∈ r, c j * A (V j) ω := by
    induction r using Finset.induction_on with
    | empty =>
      simpa using (Lp.coeFn_zero ℝ 2 μ)
    | @insert j r hj ih =>
      simp only [Finset.sum_insert hj, map_add, map_smul]
      filter_upwards [Lp.coeFn_add (c j • A (V j)) (A (∑ i ∈ r, c i • V i)),
        Lp.coeFn_smul (c j) (A (V j)), ih] with ω hadd hmul hprev
      simp only [Pi.add_apply] at hadd
      simp only [Pi.smul_apply, smul_eq_mul] at hmul
      rw [hadd, hmul, hprev]
  change μ.map (fun ω ↦ ∑ j ∈ s, c j * A (V j) ω) = _
  rw [← Measure.map_congr (hsum s)]
  exact latentWhite_law μ G b _


/-- The physical-time variance of every linear combination, written directly
as the normalized fBM Gram form rather than as an unspecified Hilbert norm. -/
theorem originalKernel_sum_cov {J : Type*} (H : PositiveHurst) (t : J → ℝ)
    (ht : ∀ j, 0 ≤ t j) (c : J → ℝ) (s : Finset J) :
    ‖∑ j ∈ s, c j • originalKernel H (t j)‖^2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * originalCovariance H (t i) (t j) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [originalKernel_cov H (ht j) (ht i), originalCovariance_comm H (t j) (t i)]
  ring

theorem originalProcess_finite_law_covariance [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (c : J → ℝ) (s : Finset J) :
    μ.map (fun ω ↦ ∑ j ∈ s, c j * originalProcess μ G b H (t j) ω) =
      gaussianReal 0 ⟨∑ i ∈ s, ∑ j ∈ s, c i * c j * originalCovariance H (t i) (t j),
        by rw [← originalKernel_sum_cov H t ht c s]; exact sq_nonneg _⟩ := by
  simpa only [originalKernel_sum_cov H t ht c s] using originalProcess_finite_law μ G b H t c s

#print axioms originalKernel_cov
#print axioms originalProcess_increment_law
#print axioms originalProcess_finite_law_covariance

end PositiveHurstFBM
