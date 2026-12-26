import KleinGordonNonlinearPowerDifference

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem geometric_linear_majorant (n : ℕ) : (n+5:ℝ)≤5*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

theorem wiener_nonlinear_sum_absolute (d : ℕ→ℂ) (A r : ℝ) (hA : 0≤A) (hr : 0≤r)
    (hsmall : A*r≤1/4) (hd : ∀ n,‖d n‖≤A^(n+1)) (v : Wiener) (hv : ‖v‖≤r) :
    Summable (fun n=>‖d n • wienerPowerPositive v (n+3)‖) := by
  have hs : Summable (fun n : ℕ=>(A*r^3)*(1/4:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)).mul_left _
  apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro n
  rw [norm_smul]
  refine (mul_le_mul (hd n) (wiener_positive_power_norm v r hr hv (n+2)) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (A*r^3)*(A*r)^n := by rw [mul_pow,pow_succ,show n+2+1=n+3 by rfl,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hA hr) hsmall _) (by positivity)

/-- Actual analytic nonlinearity minus its cubic term has uniform fourth
order Lipschitz loss. All higher (odd) powers are summed in Wiener norm. -/
theorem inner_nonlinear_higher_difference_bound
    (d : ℕ→ℂ) (A r : ℝ) (hA : 0≤A) (hr : 0≤r) (hsmall : A*r≤1/4)
    (hd : ∀ n,‖d n‖≤A^(n+1)) (h1 : d 1=0)
    (v w : Wiener) (hv : ‖v‖≤r) (hw : ‖w‖≤r) :
    ‖innerNonlinear d v-innerNonlinear d w-
      d 0 • (wienerPowerPositive v 3-wienerPowerPositive w 3)‖≤10*A^3*r^4*‖v-w‖ := by
  let V : ℕ→Wiener := fun n=>d n • wienerPowerPositive v (n+3)
  let W : ℕ→Wiener := fun n=>d n • wienerPowerPositive w (n+3)
  have hV := (wiener_nonlinear_sum_absolute d A r hA hr hsmall hd v hv).of_norm
  have hW := (wiener_nonlinear_sum_absolute d A r hA hr hsmall hd w hw).of_norm
  change Summable V at hV
  change Summable W at hW
  have hD := hV.sub hW
  let T : ℕ→Wiener := fun n=>V (n+2)-W (n+2)
  have he : innerNonlinear d v-innerNonlinear d w-d 0 •
      (wienerPowerPositive v 3-wienerPowerPositive w 3) = ∑' n,T n := by
    change (∑' n,V n)-(∑' n,W n)-d 0 •
      (wienerPowerPositive v 3-wienerPowerPositive w 3)=_
    rw [←hV.tsum_sub hW,←hD.sum_add_tsum_nat_add 2]
    change (∑ n∈Finset.range 2,(V n-W n))+(∑' n,T n)-_ =_
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,V,W,h1,zero_smul,sub_self,add_zero,smul_sub]
    abel
  rw [he]
  have hm : ∀ n,‖T n‖≤(5*A^3*r^4*‖v-w‖)*(1/2:ℝ)^n := by
    intro n
    unfold T V W
    rw [←smul_sub,norm_smul]
    refine (mul_le_mul (hd (n+2)) (wiener_positive_power_difference v w r hr hv hw (n+4)) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = (A^3*r^4*‖v-w‖)*((n+5:ℝ)*(A*r)^n) := by
        push_cast
        rw [mul_pow,show n+2+1=n+3 by rfl,pow_add A n 3,pow_add r n 4]
        ring
      _ ≤ (A^3*r^4*‖v-w‖)*((5*2^n)*(1/4:ℝ)^n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (geometric_linear_majorant n) (pow_le_pow_left₀ (mul_nonneg hA hr) hsmall _) (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc 5,←mul_pow];norm_num;ring
  have hg := summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  have hs := hg.mul_left (5*A^3*r^4*‖v-w‖)
  have hT := hs.of_nonneg_of_le (fun _=>norm_nonneg _) hm
  refine (norm_tsum_le_tsum_norm hT).trans ((hT.tsum_le_tsum hm hs).trans_eq ?_)
  rw [Summable.tsum_mul_left _ hg,tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)]
  ring

end KGActual
#print axioms KGActual.wiener_nonlinear_sum_absolute
#print axioms KGActual.inner_nonlinear_higher_difference_bound
