import BoseEndpointSquare
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Kronecker
noncomputable section
namespace BoseTransfer
open Classical

private theorem indicator_sum_le_one {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    (hu : ∀ i j, p i → p j → i = j) :
    (∑ i : X, if p i then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun h' => hj (hu _ _ h' hi))
    · simp
  · push_neg at h
    simp [h]

private theorem shift_pair_apply (Q : ℕ) (r : ℤ) (i j : PairConfig Q Q) :
    (siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) i j =
      if ((i.1.val : ℤ) = j.1.val + r ∧ (i.2.val : ℤ) = j.2.val + r) then 1 else 0 := by
  change siteBoundaryShift Q r i.1 j.1 * siteBoundaryShift Q r i.2 j.2 = _
  unfold siteBoundaryShift
  split <;> rename_i h <;> simp [h]

private theorem shift_pair_rows (Q : ℕ) (r : ℤ) (i : PairConfig Q Q) :
    (∑ j, (siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) i j) ≤ 1 := by
  simp_rw [shift_pair_apply]
  apply indicator_sum_le_one
  intro u v hu hv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem shift_pair_cols (Q : ℕ) (r : ℤ) (j : PairConfig Q Q) :
    (∑ i, (siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) i j) ≤ 1 := by
  simp_rw [shift_pair_apply]
  apply indicator_sum_le_one
  intro u v hu hv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem gram_shift_trace_bound (Q : ℕ) (r : ℤ) (D : Mat (PairConfig Q Q)) :
    pairedShiftReadout Q r (D * Dᵀ) ≤ (D * Dᵀ).trace := by
  let S := siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r
  let M := D*Dᵀ
  change (S*M).trace ≤ M.trace
  have hnn (i : PairConfig Q Q) : 0 ≤ M i i := by
    simp only [M,Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (D i k)
  have hd (i j : PairConfig Q Q) : 2 * M j i ≤ M i i + M j j := by
    simp only [M,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (D i k-D j k)]
  have hnS (i j : PairConfig Q Q) : 0 ≤ S i j := by
    change 0 ≤ (siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) i j
    rw [shift_pair_apply]
    split <;> norm_num
  have hl : ∑ i, ∑ j, S i j * M i i ≤ M.trace := by
    simp only [← Finset.sum_mul, Matrix.trace, Matrix.diag]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (shift_pair_rows Q r i) (hnn i)).trans (by rw [one_mul])
  have hr : ∑ i, ∑ j, S i j * M j j ≤ M.trace := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Matrix.trace, Matrix.diag]
    exact Finset.sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_right (shift_pair_cols Q r j) (hnn j)).trans (by rw [one_mul])
  have hsum : 2 * (S*M).trace ≤ M.trace + M.trace := by
    calc
      _ = ∑ i, ∑ j, S i j * (2 * M j i) := by
        simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, S i j * (M i i + M j j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hd i j) (hnS i j)
      _ = (∑ i, ∑ j, S i j * M i i) + ∑ i, ∑ j, S i j * M j j := by
        simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hl hr
  linarith

theorem doubled_exp_is_gram (Q : ℕ) (β U μ J : ℝ) :
    ∃ D : Mat (PairConfig Q Q), matExp ((-β) • doubledH Q Q U μ J) 1 = D * Dᵀ := by
  let H := doubledH Q Q U μ J
  let A : Mat (PairConfig Q Q) := (-β/2) • H
  let D := NormedSpace.exp ℝ A
  have hh : Hᵀ = H := by
    have ht := doubled_isHermitian Q Q U μ J
    unfold Matrix.IsHermitian at ht
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  have ha : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [A,Matrix.transpose_smul,hh]
  have hD : Dᵀ = D := by
    have ht := Matrix.IsHermitian.exp ℝ ha
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  refine ⟨D,?_⟩
  rw [hD]
  have hs : (-β) • H = A+A := by
    unfold A
    rw [← add_smul]
    congr 1
    ring
  simp only [matExp,one_smul]
  rw [hs,Matrix.exp_add_of_commute ℝ A A (Commute.refl A)]

theorem actual_endpoint_trace_uniform (Q : ℕ) {β U μ J : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (r : ℤ) (s : Bool) :
    (∫⁻ a, ENNReal.ofReal ((cutoffEndpointKernel Q β U μ J r s a)^2) ∂bondMeasure) ≤
      ENNReal.ofReal (Real.exp (2*β*weightC U μ (J/2)) * ((1-Real.exp (-β*(U/4)))⁻¹)^2) := by
  rw [endpoint_square_actual_trace Q β U μ J (mul_nonneg hβ.le hJ)]
  apply ENNReal.ofReal_le_ofReal
  have hb : pairedShiftReadout Q r (matExp ((-β) • doubledH Q Q U μ (J/2)) 1) ≤
      (matExp ((-β) • doubledH Q Q U μ (J/2)) 1).trace := by
    obtain ⟨D,hD⟩ := doubled_exp_is_gram Q β U μ (J/2)
    rw [hD]
    exact gram_shift_trace_bound Q r D
  exact hb.trans (by
    simpa only [matExp,one_smul] using doubled_heat_trace_uniform hβ hU (show 0 ≤ J/2 by positivity) Q Q)

#print axioms endpoint_square_actual_trace
#print axioms actual_endpoint_trace_uniform
end BoseTransfer

namespace BoseTransfer

def ennEndpointKernel (β U μ J : ℝ) (r : ℤ) (s : Bool) (a : BondHistory) : ℝ≥0∞ :=
  ⨆ Q : ℕ, ENNReal.ofReal (cutoffEndpointKernel Q β U μ J r s a)

def realEndpointKernel (β U μ J : ℝ) (r : ℤ) (s : Bool) (a : BondHistory) : ℝ :=
  (ennEndpointKernel β U μ J r s a).toReal

theorem cutoffEndpoint_measurable (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s : Bool) :
    Measurable (cutoffEndpointKernel Q β U μ J r s) := by
  have hm := actual_shifted_bond_measurable Q β U μ J r
  cases s
  · exact hm.comp (measurable_const.prodMk measurable_id)
  · exact hm.comp (measurable_id.prodMk measurable_const)

theorem cutoffEndpoint_mono (β U μ J : ℝ) (r : ℤ) (s : Bool) (a : BondHistory) :
    Monotone (fun Q => cutoffEndpointKernel Q β U μ J r s a) := by
  cases s <;> exact shiftedBondKernel_monotone β U μ J r

theorem cutoffEndpoint_nonneg (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s : Bool) (a : BondHistory) :
    0 ≤ cutoffEndpointKernel Q β U μ J r s a := by
  cases s <;> exact shifted_nn Q β U μ J r _ _

theorem ennEndpoint_measurable (β U μ J : ℝ) (r : ℤ) (s : Bool) :
    Measurable (ennEndpointKernel β U μ J r s) :=
  Measurable.iSup fun Q => (cutoffEndpoint_measurable Q β U μ J r s).ennreal_ofReal

theorem actual_endpoint_uncut_uniform {β U μ J : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (r : ℤ) (s : Bool) :
    (∫⁻ a, ennEndpointKernel β U μ J r s a ^ 2 ∂bondMeasure) ≤
      ENNReal.ofReal (Real.exp (2*β*weightC U μ (J/2)) * ((1-Real.exp (-β*(U/4)))⁻¹)^2) := by
  let F (Q : ℕ) (a : BondHistory) := ENNReal.ofReal (cutoffEndpointKernel Q β U μ J r s a)
  have hm (a : BondHistory) : Monotone (fun Q => F Q a) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (cutoffEndpoint_mono β U μ J r s a hij)
  have he (a : BondHistory) : ennEndpointKernel β U μ J r s a ^ 2 = ⨆ Q : ℕ, F Q a ^ 2 := by
    rw [pow_two,ennEndpointKernel,ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    change (⨆ i, ⨆ j, F i a * F j a) = _
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun j => ?_
      exact (mul_le_mul' (hm a (le_max_left i j)) (hm a (le_max_right i j))).trans
        (le_iSup_of_le (max i j) (le_of_eq (pow_two _).symm))
    · exact iSup_le fun i => le_iSup_of_le i (le_iSup_of_le i (le_of_eq (pow_two _)))
  simp_rw [he]
  rw [lintegral_iSup (fun Q => (cutoffEndpoint_measurable Q β U μ J r s).ennreal_ofReal.pow_const 2)
    (fun i j hij a => pow_le_pow_left' (hm a hij) _)]
  apply iSup_le
  intro Q
  simp only [F,← ENNReal.ofReal_pow (cutoffEndpoint_nonneg Q β U μ J r s _)]
  exact actual_endpoint_trace_uniform Q hβ hU hJ r s

theorem ennEndpoint_finite_ae {β U μ J : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (r : ℤ) (s : Bool) :
    ∀ᵐ a : BondHistory ∂bondMeasure, ennEndpointKernel β U μ J r s a ≠ ∞ := by
  have hb := actual_endpoint_uncut_uniform (μ:=μ) hβ hU hJ r s
  have hh := ae_lt_top' ((ennEndpoint_measurable β U μ J r s).aemeasurable.pow_const 2)
    (ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top))
  filter_upwards [hh] with a ha
  intro h
  simp [h] at ha

theorem actual_endpoint_memLp {β U μ J : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (r : ℤ) (s : Bool) :
    MemLp (realEndpointKernel β U μ J r s) 2 bondMeasure := by
  refine ⟨(ennEndpoint_measurable β U μ J r s).ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  have e : (fun a : BondHistory => ‖realEndpointKernel β U μ J r s a‖ₑ ^ (2:ℝ≥0∞).toReal) =ᵐ[bondMeasure]
      fun a => ennEndpointKernel β U μ J r s a ^ (2:ℕ) := by
    filter_upwards [ennEndpoint_finite_ae (μ:=μ) hβ hU hJ r s] with a ha
    rw [realEndpointKernel,Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha]
    simp
  rw [lintegral_congr_ae e]
  exact (actual_endpoint_uncut_uniform (μ:=μ) hβ hU hJ r s).trans_lt ENNReal.ofReal_lt_top

#print axioms actual_endpoint_memLp
end BoseTransfer
