import CHKPlanarTrace
import Mathlib.Analysis.PSeries
open scoped ENNReal
namespace CHKClock

theorem node_axis_radius (n : ℕ) :
    Real.sqrt (radialSq (pairNode n 0)) = n ∧
    Real.sqrt (radialSq (pairNode 0 n)) = n := by
  simp [pairNode_radial]

theorem planarLogTrial_clip {R t : ℝ} (hR : 1<R) (ht : 1≤t) :
    planarLogTrial R t = 1-Real.log (min t R)/Real.log R := by
  have hln : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  by_cases h1 : t≤1
  · have ht' : t=1 := le_antisymm h1 ht
    simp [ht',planarLogTrial,min_eq_left hR.le]
  · by_cases hr : t<R
    · rw [planarLogTrial,if_neg h1,if_pos hr,min_eq_left hr.le,
        Real.log_div (zero_lt_one.trans hR).ne' (zero_lt_one.trans_le ht).ne']
      field_simp
    · simp [planarLogTrial,h1,hr,min_eq_right (le_of_not_gt hr),hln]

theorem radial_log_step {R : ℝ} (hR : 1<R) (n : ℕ) (hn : 1≤n) :
    |planarLogTrial R (n+1)-planarLogTrial R n|≤((n:ℝ)*Real.log R)⁻¹ := by
  have hL : 0<Real.log R := Real.log_pos hR
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hnp : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hL0 : Real.log R ≠ 0 := hL.ne'
  rw [planarLogTrial_clip hR hn1,planarLogTrial_clip hR (by linarith)]
  by_cases h : R≤n
  · rw [min_eq_right h,min_eq_right (by linarith : R≤(n:ℝ)+1)]
    simp
    positivity
  · have hnR := lt_of_not_ge h
    let v := min ((n:ℝ)+1) R
    have hv0 : 0<v := by dsimp [v]; positivity
    have hv : (n:ℝ)≤v := le_min (by linarith) hnR.le
    have hvm : v≤(n:ℝ)+1 := min_le_left _ _
    have hlog : Real.log (n:ℝ) ≤ Real.log v := Real.log_le_log hnp hv
    rw [min_eq_left hnR.le]
    change |1-Real.log v/Real.log R-(1-Real.log (n:ℝ)/Real.log R)| ≤ _
    rw [abs_of_nonpos (by have hh := div_le_div_of_nonneg_right hlog hL.le; linarith)]
    have hh := Real.log_le_sub_one_of_pos (div_pos hv0 hnp)
    rw [Real.log_div hv0.ne' hnp.ne'] at hh
    have hk : v/(n:ℝ)≤((n:ℝ)+1)/(n:ℝ) := div_le_div_of_nonneg_right hvm hnp.le
    have hs : (Real.log v-Real.log (n:ℝ)) ≤ (n:ℝ)⁻¹ := by
      have hg : ((n:ℝ)+1)/(n:ℝ) = 1+(n:ℝ)⁻¹ := by field_simp
      linarith only [hh,hk,hg]
    have hg := div_le_div_of_nonneg_right hs hL.le
    rw [sub_div] at hg
    have hEq : (n:ℝ)⁻¹ / Real.log R = ((n:ℝ)*Real.log R)⁻¹ := by rw [div_eq_mul_inv,mul_inv]
    linarith only [hg,hEq]

noncomputable def reciprocalSquareMass : ℝ≥0∞ :=
    ∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)⁻¹)^2

theorem reciprocalSquareMass_finite : reciprocalSquareMass≠⊤ := by
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)⁻¹)^2) := by
    have H := (Real.summable_nat_pow_inv.2 (show 1<(2:ℕ) by norm_num))
    simpa [Nat.cast_add,inv_pow] using (summable_nat_add_iff 1).2 H
  unfold reciprocalSquareMass
  have hn (n : ℕ) : (0:ℝ) ≤ ((n:ℝ)+1)⁻¹ := by positivity
  simp_rw [← ENNReal.ofReal_pow (hn _)]
  exact h.tsum_ofReal_ne_top

theorem sampled_axis_bound {R : ℝ} (hR : 1<R) :
    (∑' n,edgeH (wedgeNodalSample R) n 0) + (∑' n,edgeV (wedgeNodalSample R) 0 n)
      ≤ 2 * ENNReal.ofReal ((Real.log R)⁻¹)^2 * reciprocalSquareMass := by
  have hL : 0<Real.log R := Real.log_pos hR
  have hpoint (n : ℕ) :
      edgeH (wedgeNodalSample R) n 0 = edgeV (wedgeNodalSample R) 0 n ∧
      edgeH (wedgeNodalSample R) n 0 =
        ENNReal.ofReal ((planarLogTrial R n-planarLogTrial R (n+1))^2) := by
    have h0 := (node_axis_radius n)
    have h1 := (node_axis_radius (n+1))
    have hEqH : edgeH (wedgeNodalSample R) n 0 =
        ENNReal.ofReal ((planarLogTrial R n-planarLogTrial R (n+1))^2) := by
      unfold edgeH planarEdgeSquare pairAsNode wedgeNodalSample
      simp only [h0.1,h1.1,Nat.cast_add,Nat.cast_one]
    have hEqV : edgeV (wedgeNodalSample R) 0 n =
        ENNReal.ofReal ((planarLogTrial R n-planarLogTrial R (n+1))^2) := by
      unfold edgeV planarEdgeSquare pairAsNode wedgeNodalSample
      simp only [h0.2,h1.2,Nat.cast_add,Nat.cast_one]
    exact ⟨hEqH.trans hEqV.symm,hEqH⟩
  have hz : edgeH (wedgeNodalSample R) 0 0 = 0 := by
    rw [(hpoint 0).2]
    norm_num [planarLogTrial]
  have hstep (n : ℕ) : edgeH (wedgeNodalSample R) (n+1) 0 ≤
      ENNReal.ofReal ((Real.log R)⁻¹)^2 * ENNReal.ofReal (((n:ℝ)+1)⁻¹)^2 := by
    rw [(hpoint (n+1)).2]
    have hh := radial_log_step hR (n+1) (by omega)
    rw [abs_sub_comm] at hh
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    have h1 : 0≤(Real.log R)⁻¹ := inv_nonneg.2 hL.le
    have h2 : 0≤((n:ℝ)+1)⁻¹ := by positivity
    rw [← ENNReal.ofReal_pow h1,← ENNReal.ofReal_pow h2,← ENNReal.ofReal_mul (pow_nonneg h1 _),← mul_pow,← mul_inv]
    exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using hh')
  simp_rw [← (hpoint _).1]
  rw [← two_mul,← sum_nat_head_tail (fun n => edgeH (wedgeNodalSample R) n 0),hz,zero_add,
    mul_assoc,← ENNReal.tsum_mul_left,reciprocalSquareMass,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left' (ENNReal.tsum_le_tsum hstep) _
end CHKClock
