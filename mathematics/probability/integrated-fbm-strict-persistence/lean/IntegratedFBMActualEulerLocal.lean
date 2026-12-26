import IntegratedFBMActualDilationProvider
namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

def lampertiLogSum (κ x : ℝ) : ℝ :=
   ∑' j : ℕ, Real.log (1+x^2*lampertiReciprocal κ j)

def lampertiEulerProduct (κ x : ℝ) : ℝ :=
  ∏' j : ℕ, (1+x^2*lampertiReciprocal κ j)

def lampertiSumCoeff (κ : ℝ) : ℝ := ∑' j : ℕ, lampertiReciprocal κ j

theorem actual_reciprocal_nonneg (κ : ℝ) (j : ℕ) :
    0 ≤ lampertiReciprocal κ j := by unfold lampertiReciprocal; positivity

theorem actual_reciprocal_le_one {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) :
    lampertiReciprocal κ j ≤ 1 := by
  unfold lampertiReciprocal
  have H : (1 : ℝ) ≤ (1+κ+(j:ℝ))^2 := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    nlinarith
  exact (inv_le_one₀ (by linarith : 0 < (1+κ+(j:ℝ))^2)).2 H

theorem actual_log_one_plus_quadratic (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ Real.log (1+u) ∧
    u-u^2 ≤ Real.log (1+u) ∧ Real.log (1+u) ≤ u := by
  have h1 : 0 < 1+u := by linarith
  refine ⟨Real.log_nonneg (by linarith),?_,?_⟩
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
    have E : (u-u^2)*(1+u) ≤ (1+u)-1 := by
      nlinarith [mul_nonneg hu (sq_nonneg u)]
    rw [inv_eq_one_div, le_sub_iff_add_le]
    apply (mul_le_mul_iff_left₀ h1).mp
    rw [add_mul,div_mul_cancel₀ _ (ne_of_gt h1),one_mul]
    linarith
  · linarith [Real.log_le_sub_one_of_pos h1]

theorem actual_log_sum_bounds {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    0 ≤ lampertiLogSum κ x ∧
      (x^2-x^4)*lampertiSumCoeff κ ≤ lampertiLogSum κ x ∧
      lampertiLogSum κ x ≤ x^2*lampertiSumCoeff κ := by
  have ha := lampertiReciprocal_summable hκ
  have hlog := lamperti_log_summable (x:=x) hκ
  have hlo (j : ℕ) : (x^2-x^4)*lampertiReciprocal κ j ≤
      Real.log (1+x^2*lampertiReciprocal κ j) := by
    let a := lampertiReciprocal κ j
    have han : 0 ≤ a := actual_reciprocal_nonneg κ j
    have hal : a ≤ 1 := actual_reciprocal_le_one hκ j
    have hsq : a^2 ≤ a := by nlinarith [mul_nonneg han (sub_nonneg.mpr hal)]
    have E := (actual_log_one_plus_quadratic (x^2*a) (mul_nonneg (sq_nonneg x) han)).2.1
    have H := mul_le_mul_of_nonneg_left hsq (show 0 ≤ x^4 by positivity)
    change (x^2-x^4)*a ≤ Real.log (1+x^2*a)
    nlinarith only [E,H]
  have hhi (j : ℕ) : Real.log (1+x^2*lampertiReciprocal κ j) ≤ x^2*lampertiReciprocal κ j :=
    (actual_log_one_plus_quadratic _ (mul_nonneg (sq_nonneg _) (actual_reciprocal_nonneg _ _))).2.2
  have hnon (j : ℕ) : 0 ≤ Real.log (1+x^2*lampertiReciprocal κ j) :=
    (actual_log_one_plus_quadratic _ (mul_nonneg (sq_nonneg _) (actual_reciprocal_nonneg _ _))).1
  refine ⟨tsum_nonneg hnon,?_,?_⟩
  · unfold lampertiLogSum lampertiSumCoeff
    rw [← tsum_mul_left]
    exact (ha.mul_left (x^2-x^4)).tsum_le_tsum hlo hlog
  · unfold lampertiLogSum lampertiSumCoeff
    rw [← tsum_mul_left]
    exact hlog.tsum_le_tsum hhi (ha.mul_left (x^2))

theorem actual_lamperti_log_continuous {κ : ℝ} (hκ : 0 ≤ κ) :
    Continuous (lampertiLogSum κ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R : ℝ := |x|+1
  have hR : 0≤R := by unfold R; positivity
  have hs : Set.Icc (-R) R ∈ 𝓝 x := by
    apply Icc_mem_nhds <;> unfold R <;> linarith [neg_abs_le x,le_abs_self x]
  apply ContinuousOn.continuousAt _ hs
  unfold lampertiLogSum
  apply continuousOn_tsum (u:=fun j => R^2*lampertiReciprocal κ j)
  · intro j
    exact (Continuous.log (continuous_const.add (continuous_id.pow 2 |>.mul continuous_const))
      (fun t => ne_of_gt (lampertiFactor_pos κ t j))).continuousOn
  · exact (lampertiReciprocal_summable hκ).mul_left _
  · intro j t ht
    rw [Real.norm_eq_abs,abs_of_nonneg
      (actual_log_one_plus_quadratic _ (mul_nonneg (sq_nonneg t) (actual_reciprocal_nonneg κ j))).1]
    refine (actual_log_one_plus_quadratic _ (mul_nonneg (sq_nonneg t) (actual_reciprocal_nonneg κ j))).2.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (actual_reciprocal_nonneg κ j)
    rw [←sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2

theorem actual_lamperti_euler_eq_exp {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    lampertiEulerProduct κ x = Real.exp (lampertiLogSum κ x) := by
  exact (actual_exp_tsum_log_eq_tprod _ (lampertiFactor_pos κ x) (lamperti_log_summable hκ)).symm

theorem actual_lamperti_euler_continuous {κ : ℝ} (hκ : 0 ≤ κ) :
    Continuous (lampertiEulerProduct κ) := by
  have E : lampertiEulerProduct κ = fun x => Real.exp (lampertiLogSum κ x) :=
    funext (actual_lamperti_euler_eq_exp hκ)
  rw [E]
  exact Real.continuous_exp.comp (actual_lamperti_log_continuous hκ)

theorem actual_lamperti_sum_coeff_nonneg (κ : ℝ) : 0 ≤ lampertiSumCoeff κ :=
  tsum_nonneg (actual_reciprocal_nonneg κ)

theorem actual_lamperti_euler_expansion {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ x, |x|≤δ →
      |lampertiEulerProduct κ x - (1+lampertiSumCoeff κ*x^2)| ≤ C*|x|^4 := by
  let A := lampertiSumCoeff κ
  let δ : ℝ := 1/(A+1)
  have hA : 0≤A := actual_lamperti_sum_coeff_nonneg κ
  have hδ : 0<δ := div_pos zero_lt_one (by linarith)
  have hδ1 : δ≤1 := (div_le_iff₀ (by linarith : 0<A+1)).2 (by linarith)
  refine ⟨A^2+A,δ,by positivity,hδ,hδ1,?_⟩
  intro x hx
  have H := actual_log_sum_bounds hκ x
  let L := lampertiLogSum κ x
  have hn : 0≤L := H.1
  have hl : (x^2-x^4)*A≤L := H.2.1
  have hh : L≤x^2*A := H.2.2
  have hs : x^2≤δ := by
    rw [←sq_abs]
    nlinarith [abs_nonneg x,hx.trans hδ1,mul_nonneg (abs_nonneg x) (sub_nonneg.mpr (hx.trans hδ1))]
  have hδA : δ*(A+1)=1 := div_mul_cancel₀ 1 (by linarith)
  have hL : |L|≤1 := by
    rw [abs_of_nonneg hn]
    nlinarith [mul_le_mul_of_nonneg_right hs hA]
  have he := Real.abs_exp_sub_one_sub_id_le hL
  have hLsq : L^2≤(x^2*A)^2 := pow_le_pow_left₀ hn hh 2
  have hdif : |L-x^2*A|≤A*x^4 := by
    rw [abs_le]
    constructor <;> nlinarith only [hl,hh,hA,show 0≤A*x^4 by positivity]
  rw [actual_lamperti_euler_eq_exp hκ]
  change |Real.exp L-(1+A*x^2)| ≤ (A^2+A)*|x|^4
  calc
    _ = |(Real.exp L-1-L)+(L-x^2*A)| := by congr 1; ring
    _ ≤ |Real.exp L-1-L|+|L-x^2*A| := abs_add_le _ _
    _ ≤ L^2+A*x^4 := add_le_add he hdif
    _ ≤ (A^2+A)*|x|^4 := by rw [show |x|^4=x^4 by rw [show |x|^4=(|x|^2)^2 by ring,sq_abs]; ring]; nlinarith only [hLsq]

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_log_one_plus_quadratic
#print axioms IntegratedFBM.actual_log_sum_bounds
#print axioms IntegratedFBM.actual_lamperti_log_continuous
#print axioms IntegratedFBM.actual_lamperti_euler_eq_exp
#print axioms IntegratedFBM.actual_lamperti_euler_continuous
#print axioms IntegratedFBM.actual_lamperti_euler_expansion
