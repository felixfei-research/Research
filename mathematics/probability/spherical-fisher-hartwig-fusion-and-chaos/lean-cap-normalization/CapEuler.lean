import CapUncapped
open Filter
open scoped Topology
noncomputable section
namespace SphericalCap

theorem gammaShift_prod (s : ℝ) (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + n) = Real.Gamma s * ∏ i ∈ Finset.range n, (s+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

theorem gammaSeq_shift_exact (b : ℝ) (hb : b < 1) (n : ℕ) (hn : 0 < n) :
    Real.GammaSeq (1-b) n *
      (Real.Gamma ((n:ℝ)+1-b) / Real.Gamma ((n:ℝ)+1) * (n:ℝ)^b) =
      Real.Gamma (1-b) * ((n:ℝ)/((n:ℝ)+1-b)) := by
  have hs : 0 < 1-b := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < (n:ℝ)+1-b := by linarith
  have hp : 0 < ∏ i ∈ Finset.range n, (1-b+(i:ℝ)) := by
    exact Finset.prod_pos fun i _ => by positivity
  rw [Real.GammaSeq, Real.Gamma_nat_eq_factorial, Finset.prod_range_succ,
    show (n:ℝ)+1-b = 1-b+n by ring, gammaShift_prod _ hs]
  have hc : 0 < (n.factorial:ℝ) := by positivity
  rw [show (1-b:ℝ) = 1 + -b by ring, Real.rpow_add hn',
    Real.rpow_one, Real.rpow_neg hn'.le]
  have he : (n:ℝ)^b ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have hq' : 0 < 1-b+(n:ℝ) := by linarith
  simp only [div_eq_mul_inv, mul_inv_rev]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  field_simp [hp.ne', hc.ne', hq'.ne', he]
  generalize hP : (∏ x ∈ Finset.range n, (1-b+(x:ℝ))) = P at *
  exact mul_div_mul_right _ _ hp.ne'

theorem gammaLogCorrection_tendsto_zero (b : ℝ) (hb : b < 1) :
    Tendsto (fun n : ℕ => gammaLogCorrection b (n+1)) atTop (𝓝 0) := by
  have hs : 0 < 1-b := by linarith
  have hΓ := Real.GammaSeq_tendsto_Gamma (1-b)
  have hΓpos := Real.Gamma_pos_of_pos hs
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hvan : Tendsto (fun n : ℕ => (1-b)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hdiv0 := (tendsto_const_nhds.add hvan : Tendsto
      (fun n : ℕ => 1+(1-b)/(n:ℝ)) atTop (𝓝 (1+0))).inv₀ (by norm_num)
  have hdiv : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1-b)) atTop (𝓝 1) := by
    simp only [add_zero, inv_one] at hdiv0
    apply hdiv0.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
    have hpos : 0 < 1+(1-b)/(n:ℝ) := by positivity
    have hd : 0 < (n:ℝ)+1-b := by linarith
    field_simp [hnr.ne', hd.ne', hpos.ne']
    <;> ring
  have hr := (hdiv.const_mul (Real.Gamma (1-b))).div hΓ hΓpos.ne'
  simp only [mul_one, div_self hΓpos.ne'] at hr
  have hr' : Tendsto (fun n : ℕ => Real.Gamma ((n:ℝ)+1-b) /
      Real.Gamma ((n:ℝ)+1) * (n:ℝ)^b) atTop (𝓝 1) := by
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
    have hgpos : 0 < Real.GammaSeq (1-b) n := by
      unfold Real.GammaSeq
      positivity
    apply (div_eq_iff hgpos.ne').2
    rw [mul_comm]
    exact (gammaSeq_shift_exact b hb n hn0).symm
  have hlog := hr'.log (by norm_num)
  rw [Real.log_one] at hlog
  have hv' := (tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop hn : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => 1+(1:ℝ)/n) atTop (𝓝 (1+0))).log (by norm_num)
  simp only [add_zero, Real.log_one] at hv'
  have h := hlog.add (hv'.const_mul b)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hp : 0 < (n:ℝ)+1-b := by linarith
  have hp' : 0 < (n:ℝ)+1 := by linarith
  have hh : 1+(1:ℝ)/n = ((n:ℝ)+1)/n := by field_simp
  unfold gammaLogCorrection
  rw [Real.log_mul (div_ne_zero (Real.Gamma_pos_of_pos hp).ne'
      (Real.Gamma_pos_of_pos hp').ne') (Real.rpow_pos_of_pos hnr _).ne',
     Real.log_div (Real.Gamma_pos_of_pos hp).ne' (Real.Gamma_pos_of_pos hp').ne',
     Real.log_rpow hnr, hh, Real.log_div hp'.ne' hnr.ne']
  ring

#print axioms gammaSeq_shift_exact
#print axioms gammaLogCorrection_tendsto_zero
end SphericalCap
