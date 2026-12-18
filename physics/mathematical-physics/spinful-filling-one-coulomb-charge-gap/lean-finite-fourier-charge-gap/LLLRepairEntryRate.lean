import LLLDetectorTruncation
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem repaired_sample_entry_rate {M J : ℕ} {r ε R G a : ℝ}
    (hr : 0≤r) (hr' : r<1) (hm : 1≤(M:ℝ)) (hε : 0≤ε)
    (hε' : ε≤1/2) (hδ : (J:ℝ)^2*(2*ε)≤1)
    (hεG : ε≤G/(M:ℝ)^6) (hR : 0≤R)
    (hb : (J:ℝ)^2*R^2≤a*sampleConst^2*(M:ℝ))
    (U : Matrix (Fin M) (Fin J) ℂ) (hG : (U.conjTranspose*U).IsHermitian)
    (hE : ∀ j, |hG.eigenvalues j-1|≤ε) (hU : ∀ i j, ‖U i j‖≤R)
    (i k : Fin M) :
    let V := U*polarRight hG
    ‖(U*Matrix.diagonal (fun j : Fin J => (r:ℂ)^j.val)*U.conjTranspose -
      V*Matrix.diagonal (fun j : Fin J => (r:ℂ)^j.val)*V.conjTranspose) i k‖ ≤
      (6*G*sampleConst^2/(1-r))*a/(M:ℝ)^5 := by
  intro V
  let δ := (J:ℝ)^2*(2*ε)*R
  have hd : 0≤δ := by dsimp [δ]; positivity
  have hdR : δ≤R := by
    dsimp [δ]
    simpa using mul_le_mul_of_nonneg_right hδ hR
  have HΔ (i : Fin M) (j : Fin J) : ‖(U-V) i j‖≤δ := by
    have h := actual_repair_column_entry_bound U hG hε' hE hU hR i j
    rw [Matrix.sub_apply, norm_sub_rev] at h
    exact h
  have HV (i : Fin M) (j : Fin J) : ‖V i j‖≤2*R := by
    have H := norm_add_le (U i j) (V i j-U i j)
    rw [add_sub_cancel] at H
    have hd' := HΔ i j
    rw [Matrix.sub_apply,norm_sub_rev] at hd'
    linarith [hU i j]
  let w := fun j : Fin J => (r:ℂ)^j.val
  have Hw : (∑ j, ‖w j‖) ≤ (1-r)⁻¹ := by
    simp only [w,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => r^n)]
    have S := hasSum_geometric_of_lt_one hr hr'
    rw [← S.tsum_eq]
    exact S.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have H := rank_one_telescope_entries U V w hd hR (by positivity : 0≤2*R) hU HV HΔ i k
  refine H.trans ?_
  refine (mul_le_mul_of_nonneg_left Hw (mul_nonneg hd (by positivity))).trans ?_
  have hp : 0 < (1-r) := sub_pos.mpr hr'
  have hg0 : 0≤G/(M:ℝ)^6 := hε.trans hεG
  calc
    _ = (6*ε*((J:ℝ)^2*R^2))*(1-r)⁻¹ := by dsimp [δ]; ring
    _ ≤ (6*(G/(M:ℝ)^6)*(a*sampleConst^2*(M:ℝ)))*(1-r)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hεG (by norm_num)) hb (by positivity)
          (mul_nonneg (by norm_num) hg0)) (inv_nonneg.mpr hp.le)
    _ = _ := by
      have hM : (M:ℝ) ≠ 0 := by linarith
      field_simp
      <;> ring

#print axioms repaired_sample_entry_rate
end
end LLLCharge
