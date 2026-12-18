import GinibreBulkCriticalInverse
import GinibreBulkLadderCoefficients

open MeasureTheory Filter Set
open scoped SchwartzMap InnerProductSpace Topology Real

namespace GinibreWall

noncomputable def bulkFiniteSchwartz (n : ℕ) (y₀ : ℝ) (f : BulkL2) : 𝓢(ℝ, ℂ) :=
  ∑ j ∈ Finset.range (n+1), bulkBN n y₀ f j • bulkPhysicalSchwartz (bulkN n) (bulkN_pos n) y₀ j

lemma bulkPhysicalBasis_coeff_self (n : ℕ) (y₀ : ℝ) (i j : ℕ) :
    bulkBN n y₀ ((bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀) i) j =
      if j=i then 1 else 0 := by
  unfold bulkBN
  rw [HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply]

theorem bulkFiniteSchwartz_toLp (n : ℕ) (y₀ : ℝ) (f : BulkL2) :
    bulkSchwartzLp (bulkFiniteSchwartz n y₀ f) = bulkPN n y₀ (bulkBandThreshold 2) f := by
  apply (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr.injective
  ext j
  change bulkBN n y₀ _ j = bulkBN n y₀ _ j
  rw [bulk_actual_first_n_projection]
  simp only [bulkFiniteSchwartz, map_sum, map_smul, ← bulkPhysicalBasis_toLp]
  change (∑ i ∈ Finset.range (n+1), (bulkBN n y₀ f i) •
    (bulkBN n y₀ ((bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀) i))) j = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    bulkPhysicalBasis_coeff_self, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma bulkEarlyEnergy_lt_four (n j : ℕ) (h : j ≤ n+1) :
    bulkOscEigen (bulkN n) j < 4 := by
  unfold bulkOscEigen
  rw [div_lt_iff₀ (bulkN_pos n)]
  unfold bulkN
  have hh : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith

lemma bulkFiniteDerivativeCore (n : ℕ) (y₀ : ℝ) (f : BulkL2) :
    ‖bulkSchwartzLp (bulkD (bulkFiniteSchwartz n y₀ f))‖ ≤
      2 * ‖bulkSchwartzLp (bulkFiniteSchwartz n y₀ f)‖ := by
  let N := bulkN n
  let hn := bulkN_pos n
  let g := bulkFiniteSchwartz n y₀ f
  let v := bulkSchwartzLp g
  let L := bulkFiniteLower N hn y₀ 4 (by norm_num)
  let R := bulkFiniteRaise N hn y₀ 4 (by norm_num)
  have hv (j : ℕ) (hj : n < j) : bulkBN n y₀ v j = 0 := by
    unfold v g
    rw [bulkFiniteSchwartz_toLp,bulk_actual_first_n_projection,if_neg (by omega)]
  have hL : bulkSchwartzLp (bulkLowerCore N y₀ g) = L v := by
    apply (bulkPhysicalBasis N hn y₀).repr.injective
    ext j
    unfold L
    rw [bulkLowerCore_coeff,bulkFiniteLower_coeff]
    by_cases h : bulkOscEigen N (j+1) < 4
    · simp [h, v]
    · have hj : n < j+1 := by by_contra hh; exact h (bulkEarlyEnergy_lt_four n (j+1) (by omega))
      have hz := hv (j+1) hj
      change (bulkPhysicalBasis N hn y₀).repr v (j+1) = 0 at hz
      simp [h,hz,v]
  have hR : bulkSchwartzLp (bulkRaiseCore N y₀ g) = R v := by
    apply (bulkPhysicalBasis N hn y₀).repr.injective
    ext j
    unfold R
    cases j with
    | zero => rw [bulkRaiseCore_coeff_zero,bulkFiniteRaise_coeff_zero]
    | succ j =>
      rw [bulkRaiseCore_coeff_succ,bulkFiniteRaise_coeff_succ]
      by_cases h : bulkOscEigen N (j+1) < 4
      · simp [h,v]
      · have hj : n < j := by by_contra hh; exact h (bulkEarlyEnergy_lt_four n (j+1) (by omega))
        have hz := hv j hj
        change (bulkPhysicalBasis N hn y₀).repr v j = 0 at hz
        simp [h,hz,v]
  have hd : bulkD g = (2:ℂ)⁻¹ • (bulkLowerCore N y₀ g - bulkRaiseCore N y₀ g) := by
    ext x
    rw [bulkD_apply]
    simp only [SchwartzMap.smul_apply, SchwartzMap.sub_apply, bulkLowerCore_apply,bulkRaiseCore_apply, smul_eq_mul]
    ring
  change ‖bulkSchwartzLp (bulkD g)‖ ≤ 2*‖v‖
  rw [hd,map_smul,map_sub,hL,hR,norm_smul]
  have hl := bulkFiniteLower_bound N hn y₀ 4 (by norm_num) v
  have hr := bulkFiniteRaise_bound N hn y₀ 4 (by norm_num) v
  have q : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [q] at hl hr
  have hs : ‖((2:ℂ)⁻¹)‖ = (1/2:ℝ) := by norm_num
  rw [hs]
  linarith [norm_sub_le (L v) (R v), show ‖L v‖ ≤ 2*‖v‖ from hl,
    show ‖R v‖ ≤ 2*‖v‖ from hr]

#print axioms bulkFiniteSchwartz_toLp
#print axioms bulkFiniteDerivativeCore

end GinibreWall
