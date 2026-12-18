import BoseResumAll
import BoseCutoffLimit

open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1500000

def doubledMarkSum (Q R : ℕ) (β J : ℝ) :=
  (2:ℝ) • (physicalB Q R β J true + physicalB Q R β J false)

theorem physical_generator (Q R : ℕ) (β U μ J : ℝ) :
    physicalA Q R β U μ + doubledMarkSum Q R β J = (-β) • doubledH Q R U μ J := by
  unfold physicalA pairDiagonalGenerator doubledMarkSum physicalB doubledH doubledCoupling
  have E : Matrix.diagonal (fun p : PairConfig Q R => -β*(site U μ p.1.val + site U μ p.2.val)) =
    (-β) • Matrix.diagonal (fun p : PairConfig Q R => site U μ p.1.val + site U μ p.2.val) :=
    show Matrix.diagonal ((-β) • (fun p : PairConfig Q R => site U μ p.1.val + site U μ p.2.val)) = _ from
      Matrix.diagonal_smul (-β) _
  rw [E,smul_sub,← smul_add,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem moment_double (Q R : ℕ) (β U μ J : ℝ) (k : ℕ) :
    (2:ℝ≥0∞)^k * physicalMoment Q R β U μ J k =
    ENNReal.ofReal (simplexTerm (physicalA Q R β U μ) (doubledMarkSum Q R β J) k 1).trace := by
  unfold physicalMoment doubledMarkSum simplexTerm
  simp_rw [timeWord_scaling]
  rw [integral_smul,Matrix.trace_smul,smul_eq_mul,ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  simp

theorem mixed_cutoff_hs_bound (Q R : ℕ) {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    (∫⁻ x : BondHistory × BondHistory, ENNReal.ofReal
      (bondKernel Q β U μ J x.1 x.2 * bondKernel R β U μ J x.1 x.2)
      ∂(bondMeasure.prod bondMeasure)) ≤
    ENNReal.ofReal (Real.exp (2*β*weightC U μ J) * ((1-Real.exp (-β*(U/4)))⁻¹)^2) := by
  have hβJ : 0≤β*J := mul_nonneg hβ.le hJ
  rw [mixed_history_partition Q R β U μ J hβJ]
  apply (regroup_shuffles _).trans
  simp_rw [moment_double]
  let A := physicalA Q R β U μ
  let B := doubledMarkSum Q R β J
  have hB : EntryNonneg B := by
    intro i j
    exact mul_nonneg (by norm_num)
      (add_nonneg (physicalB_nn Q R β J hβJ true i j) (physicalB_nn Q R β J hβJ false i j))
  rw [ENNReal.tsum_eq_iSup_sum' (s := fun k : ℕ => Finset.range (k+1))]
  · refine iSup_le fun k => ?_
    have hn (n : ℕ) : 0 ≤ (simplexTerm A B n 1).trace := by
      let f := timeWord A B n 1
      have e := traceCLM.integral_comp_comm (simplexTerm_integrable A B n 1)
      change 0 ≤ traceCLM (∫ x in timeSimplex n 1, f x)
      rw [← e]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (simplex_measurable n 1)] with x hx
      exact Finset.sum_nonneg fun i _ =>
        timeWord_nn_on A B (physicalA_offdiag _ _ _ _ _) hB n (by norm_num) x hx i i
    change (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (simplexTerm A B j 1).trace) ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hn n),←Matrix.trace_sum]
    apply ENNReal.ofReal_le_ofReal
    have hp := physical_simplex_partial_le A B (physicalA_offdiag _ _ _ _ _) hB k 1 zero_le_one
    have htr : (∑ j ∈ Finset.range (k+1), simplexTerm A B j 1).trace ≤ (matExp (A+B) 1).trace :=
      Finset.sum_le_sum fun i _ => hp i i
    have he : matExp (A+B) 1 = matExp (doubledH Q R U μ J) (-β) := by
      unfold A B
      rw [physical_generator,matExp,one_smul,matExp]
    exact htr.trans (by rw [he]; exact doubled_heat_trace_uniform hβ hU hJ Q R)
  · intro t
    refine ⟨t.sup id,fun n hn => ?_⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))

theorem physical_transfer_hilbert_schmidt {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    (∫⁻ x : BondHistory × BondHistory, infiniteBondKernel β U μ J x.1 x.2 ^ 2
      ∂(bondMeasure.prod bondMeasure)) ≤
    ENNReal.ofReal (Real.exp (2*β*weightC U μ J) * ((1-Real.exp (-β*(U/4)))⁻¹)^2) := by
  rw [physical_hs_square_limit]
  exact iSup_le fun Q => mixed_cutoff_hs_bound Q Q hβ hU hJ

end BoseTransfer
