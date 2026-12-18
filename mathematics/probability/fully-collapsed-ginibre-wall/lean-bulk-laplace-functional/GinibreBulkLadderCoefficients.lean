import GinibreBulkFiniteShift

open MeasureTheory
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace GinibreWall

lemma bulkSchwartzMode_coeff_integral (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp f) j =
      ∫ x : ℝ, bulkPhysicalSchwartz N hN y₀ j x * f x := by
  rw [HilbertBasis.repr_apply_apply,bulkPhysicalBasis_toLp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (bulkPhysicalSchwartz N hN y₀ j) 2 volume,
    SchwartzMap.coeFn_toLp f 2 volume] with x hx hf
  change bulkSchwartzLp _ x = _ at hx hf
  change ⟪bulkSchwartzLp (bulkPhysicalSchwartz N hN y₀ j) x,bulkSchwartzLp f x⟫_ℂ = _
  rw [hx,hf]
  simp [RCLike.inner_apply,bulkPhysicalSchwartz,bulkSchwartzCastReal_apply,mul_comm]

lemma bulkLadder_ibp (N y₀ : ℝ) (g f : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * bulkLowerCore N y₀ f x) = ∫ x : ℝ, bulkRaiseCore N y₀ g x * f x := by
  let V (g : 𝓢(ℝ, ℂ)) := y₀ • g + N⁻¹ • bulkWeightX g
  have hl (g : 𝓢(ℝ, ℂ)) (x : ℝ) : bulkLowerCore N y₀ g x = bulkD g x + V g x := by
    unfold bulkLowerCore V; simp [add_assoc]
  have hr (g : 𝓢(ℝ, ℂ)) (x : ℝ) : bulkRaiseCore N y₀ g x = -bulkD g x + V g x := by
    unfold bulkRaiseCore V; simp [add_assoc]
  have hv (g : 𝓢(ℝ, ℂ)) (x : ℝ) : V g x = (bulkChart N y₀ x : ℝ) • g x := by
    unfold V bulkChart
    simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, bulkWeightX_apply, Complex.real_smul]
    push_cast
    ring
  simp_rw [hl,hr,mul_add,add_mul,neg_mul]
  have h1 := integral_add (bulkSchwartz_mul_integrable g (bulkD f)) (bulkSchwartz_mul_integrable g (V f))
  have h2 := integral_add ((bulkSchwartz_mul_integrable (bulkD g) f).neg) (bulkSchwartz_mul_integrable (V g) f)
  rw [h1]
  have h2' : (∫ x : ℝ, -(bulkD g x * f x) + V g x * f x) =
      -(∫ x : ℝ, bulkD g x * f x) + ∫ x : ℝ, V g x * f x := by
    simpa only [Pi.neg_apply,integral_neg] using h2
  rw [h2']
  congr 1
  · exact SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul g f
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [hv,hv]
    simp only [Complex.real_smul]
    ring

lemma bulkLadder_ibp' (N y₀ : ℝ) (g f : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * bulkRaiseCore N y₀ f x) = ∫ x : ℝ, bulkLowerCore N y₀ g x * f x := by
  simpa only [mul_comm (g _),mul_comm (f _)] using (bulkLadder_ibp N y₀ f g).symm

theorem bulkLowerCore_coeff (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp (bulkLowerCore N y₀ f)) j =
      (bulkWeightDown N j : ℂ) * (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp f) (j+1) := by
  rw [bulkSchwartzMode_coeff_integral,bulkLadder_ibp,bulkPhysicalSchwartz_raise,
    bulkSchwartzMode_coeff_integral]
  simp_rw [SchwartzMap.smul_apply,Complex.real_smul,mul_assoc,integral_const_mul]

theorem bulkRaiseCore_coeff_zero (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp (bulkRaiseCore N y₀ f)) 0 = 0 := by
  rw [bulkSchwartzMode_coeff_integral,bulkLadder_ibp',bulkPhysicalSchwartz_lower_zero]
  simp

theorem bulkRaiseCore_coeff_succ (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp (bulkRaiseCore N y₀ f)) (j+1) =
      (bulkWeightDown N j : ℂ) * (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp f) j := by
  rw [bulkSchwartzMode_coeff_integral,bulkLadder_ibp',bulkPhysicalSchwartz_lower_succ,
    bulkSchwartzMode_coeff_integral]
  simp_rw [SchwartzMap.smul_apply,Complex.real_smul,mul_assoc,integral_const_mul]

theorem bulkFiniteLower_core (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (he' : 0 < e-2/N) (f : 𝓢(ℝ, ℂ)) :
    bulkFiniteLower N hN y₀ e he (bulkSchwartzLp f) =
      bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold (e-2/N))
        (bulkSchwartzLp (bulkLowerCore N y₀ f)) := by
  apply (bulkPhysicalBasis N hN y₀).repr.injective
  ext j
  rw [bulkFiniteLower_coeff,bulkDefFiniteCutoff_coeff,bulkLowerCore_coeff,
    bulkThresholdFn,bulkFinR]
  have h : 0 ≤ bulkOscEigen N j := by unfold bulkOscEigen; positivity
  have hh : bulkBandThreshold (e-2/N) < (1+bulkOscEigen N j)⁻¹ ↔
      bulkOscEigen N (j+1) < e := by
    rw [bulk_inv_threshold_iff _ _ he' h]
    unfold bulkOscEigen
    push_cast
    constructor <;> intro hh <;> linarith only [hh, show (2*((j:ℝ)+1)+1)/N =
      (2*(j:ℝ)+1)/N+2/N by ring]
  by_cases hj : bulkOscEigen N (j+1) < e
  · rw [if_pos hj,if_pos (hh.2 hj),one_mul]
  · rw [if_neg hj,if_neg (mt hh.1 hj),zero_mul]

theorem bulkFiniteRaise_core (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : 𝓢(ℝ, ℂ)) :
    bulkFiniteRaise N hN y₀ e he (bulkSchwartzLp f) =
      bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold e) (bulkSchwartzLp (bulkRaiseCore N y₀ f)) := by
  apply (bulkPhysicalBasis N hN y₀).repr.injective
  ext j
  cases j with
  | zero => rw [bulkFiniteRaise_coeff_zero,bulkDefFiniteCutoff_coeff,bulkRaiseCore_coeff_zero,mul_zero]
  | succ j =>
    rw [bulkFiniteRaise_coeff_succ,bulkDefFiniteCutoff_coeff,bulkRaiseCore_coeff_succ,
      bulkThresholdFn,bulkFinR]
    have h : 0 ≤ bulkOscEigen N (j+1) := by unfold bulkOscEigen; positivity
    have hh := bulk_inv_threshold_iff e (bulkOscEigen N (j+1)) he h
    by_cases hj : bulkOscEigen N (j+1) < e
    · rw [if_pos hj,if_pos (hh.2 hj),one_mul]
    · rw [if_neg hj,if_neg (mt hh.1 hj),zero_mul]

#print axioms bulkFiniteLower_core
#print axioms bulkFiniteRaise_core

end GinibreWall
