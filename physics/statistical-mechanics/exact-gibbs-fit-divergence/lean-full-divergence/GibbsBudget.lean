import GibbsTailTransfer
open scoped BigOperators
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

set_option maxHeartbeats 1000000 in
theorem material_budget_tail {r : ℕ→ℝ} (hpos : ∀ n,0<r n)
    (hdec : ∀ n,r (n+1)≤r n/4) :
    let a := fun n=>r n/4
    Summable a ∧ ∀ n, (∑' j,a (n+j)) ≤ r n/3 := by
  dsimp only
  have hbound (n j : ℕ) : r (n+j)≤r n*(1/4:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n+(j+1)=n+j+1 by omega,pow_succ]
      calc
        _ ≤ r (n+j)/4 := hdec (n+j)
        _ ≤ _ := by linarith
  have hsum (n : ℕ) : Summable (fun j=>r (n+j)/4) := by
    refine Summable.of_nonneg_of_le (g:=fun j : ℕ=>r (n+j)/4)
      (f:=fun j : ℕ=>(r n/4)*(1/4:ℝ)^j) ?_ ?_ ?_
    · intro j; exact div_nonneg (hpos (n+j)).le (by norm_num)
    · intro j
      have hh := hbound n j
      linarith
    · exact (summable_geometric_of_abs_lt_one (by norm_num : |(1/4:ℝ)|<1)).mul_left _
  refine ⟨by simpa using hsum 0,fun n=>?_⟩
  calc
    _ ≤ ∑' j, (r n/4)*(1/4:ℝ)^j := (hsum n).tsum_le_tsum
      (fun j=> by have h:=hbound n j; linarith)
      ((summable_geometric_of_abs_lt_one (by norm_num : |(1/4:ℝ)|<1)).mul_left _)
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1/4:ℝ)|<1)]
      ring
#print axioms material_budget_tail
end GibbsFit.Binary

