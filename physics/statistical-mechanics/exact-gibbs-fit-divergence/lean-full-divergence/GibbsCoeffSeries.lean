import GibbsBudget
import Mathlib.Analysis.Normed.Lp.lpSpace
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

abbrev PairCoeffs := lp (fun _ : ℕ=>ℝ) (1:ℝ≥0∞)
noncomputable def singlePairCoeff (r : ℕ) (t : ℝ) : PairCoeffs := lp.single 1 r t

theorem pairCoeffs_norm_eq (a : PairCoeffs) : ‖a‖=∑' j, |a j| := by
  simpa [Real.norm_eq_abs] using (lp.norm_eq_tsum_rpow (p:=1) (by simp) a)
theorem pairCoeffs_summable_abs (a : PairCoeffs) : Summable (fun j=>|a j|) := by
  simpa [Real.norm_eq_abs] using ((lp.memℓp a).summable (p:=1) (by simp))
theorem singlePairCoeff_norm (r : ℕ) (t : ℝ) : ‖singlePairCoeff r t‖=|t| := by
  simp [singlePairCoeff,Real.norm_eq_abs]
noncomputable def pairCoeffPartial (r : ℕ→ℕ) (t : ℕ→ℝ) (n : ℕ) : PairCoeffs :=
  ∑ j ∈ Finset.range n,singlePairCoeff (r j) (t j)
noncomputable def pairCoeffSeries (r : ℕ→ℕ) (t : ℕ→ℝ) : PairCoeffs :=
  ∑' j,singlePairCoeff (r j) (t j)

theorem pairCoeffSeries_tail_l1 (r : ℕ→ℕ) (room : ℕ→ℝ) (hpos : ∀ n,0<room n)
    (hdec : ∀ n,room (n+1)≤room n/4) (n : ℕ) :
    ‖pairCoeffSeries r (fun j=>room j/4) - pairCoeffPartial r (fun j=>room j/4) n‖ ≤ room n/3 := by
  let t j := room j/4
  obtain ⟨hs,hb⟩ := material_budget_tail hpos hdec
  change Summable t at hs
  have hSn : Summable (fun j=>‖singlePairCoeff (r j) (t j)‖) := by
    have hpos' (j : ℕ) : 0<t j := div_pos (hpos j) (by norm_num)
    simpa only [singlePairCoeff_norm,fun j=>abs_of_pos (hpos' j)] using hs
  have hbs : Summable (fun j=>singlePairCoeff (r j) (t j)) := hSn.of_norm
  have ht : pairCoeffSeries r t - pairCoeffPartial r t n =
      ∑' j,singlePairCoeff (r (n+j)) (t (n+j)) := by
    unfold pairCoeffSeries pairCoeffPartial
    rw [← hbs.sum_add_tsum_nat_add n]
    rw [add_sub_cancel_left]
    simp [Nat.add_comm]
  rw [ht]
  have hts : Summable (fun j=>‖singlePairCoeff (r (n+j)) (t (n+j))‖) := by
    have := hSn.comp_injective (show Injective (n+·) from fun _ _ hh=>Nat.add_left_cancel hh)
    exact this
  have he : (∑' j, ‖singlePairCoeff (r (n+j)) (t (n+j))‖) = ∑' j,t (n+j) := by
    apply tsum_congr
    intro j
    rw [singlePairCoeff_norm,abs_of_pos (div_pos (hpos _) (by norm_num))]
  exact (norm_tsum_le_tsum_norm hts).trans (he.trans_le (hb n))

theorem pairCoeffPartial_zero_outside (r : ℕ→ℕ) (t : ℕ→ℝ) (n j : ℕ)
    (h : ∀ i<n, r i≠j) : pairCoeffPartial r t n j=0 := by
  unfold pairCoeffPartial
  rw [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact lp.single_apply_ne _ _ _ (Ne.symm (h i (Finset.mem_range.mp hi)))
#print axioms pairCoeffSeries_tail_l1
end GibbsFit.Binary

