import VBRotationZero
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse

def vbInterpWeight (n k : ℕ) : ℝ := if k≤n then (1+(k:ℝ)^2)*((n:ℝ)+1)⁻¹^2 else 1

theorem vb_interp_nonneg (n k : ℕ) : 0≤vbInterpWeight n k := by unfold vbInterpWeight; split <;> positivity

theorem vb_interp_le_one (n k : ℕ) : vbInterpWeight n k ≤ 1 := by
  unfold vbInterpWeight
  split
  · rename_i h
    have h' : (k:ℝ)≤n := by exact_mod_cast h
    have hnp : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg k) h' 2
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hnp)).2
    nlinarith only [hp,show (0:ℝ)≤n by positivity]
  · rfl

theorem vb_interp_le_ratio (n k : ℕ) : vbInterpWeight n k ≤ (1+(k:ℝ)^2)*((n:ℝ)+1)⁻¹^2 := by
  unfold vbInterpWeight
  split
  · rfl
  · rename_i h
    have hk : (n:ℝ)+1≤k := by exact_mod_cast (show n+1≤k by omega)
    rw [inv_pow,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have hp := pow_le_pow_left₀ (show (0:ℝ)≤(n:ℝ)+1 by positivity) hk 2
    linarith

theorem vb_interp_lower_local (n k : ℕ) (hn : n≤k) : (1/2:ℝ)≤vbInterpWeight n k := by
  unfold vbInterpWeight
  split
  · rename_i h
    have he : n=k := le_antisymm hn h
    subst n
    rw [inv_pow,←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg ((k:ℝ)-1)]
  · norm_num

theorem vb_interp_sum_lower (k : ℕ) :
    ENNReal.ofReal (((k:ℝ)+1)/2)≤∑' n, ENNReal.ofReal (vbInterpWeight n k) := by
  calc
    _ = ∑ n∈Finset.range (k+1), ENNReal.ofReal (1/2:ℝ) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by norm_num)]
      congr 1
      simp [div_eq_mul_inv]
    _ ≤ ∑ n∈Finset.range (k+1), ENNReal.ofReal (vbInterpWeight n k) :=
      Finset.sum_le_sum (fun i hi=>ENNReal.ofReal_le_ofReal (vb_interp_lower_local i k (by have hh := Finset.mem_range.mp hi; omega)))
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem vb_interp_finite_upper (N k : ℕ) :
    ∑ n∈Finset.range N,vbInterpWeight n k ≤ 3*((k:ℝ)+1) := by
  have hsplit : (∑ n∈Finset.range N,vbInterpWeight n k) =
      (∑ n∈Finset.range N,if n<k then (1:ℝ) else 0) + (1+(k:ℝ)^2)*vbTail N k := by
    unfold vbTail
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : k ≤ i
    · simp [vbInterpWeight,h,not_lt_of_ge h]
    · simp [vbInterpWeight,h,lt_of_not_ge h]
  have hc : (∑ n∈Finset.range N,if n<k then (1:ℝ) else 0)≤k := by
    classical
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
    have H := Finset.card_le_card (s:= (Finset.range N).filter (fun n=>n<k)) (t:=Finset.range k)
      (fun x hx=>Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
    rw [Finset.card_range] at H
    exact_mod_cast H
  rw [hsplit]
  by_cases hk : k=0
  · subst k
    have H := vb_tail_zero_bound N
    simp at *
    linarith
  · have hkp : (0:ℕ)<k := by omega
    have h1 : (1:ℝ)≤k := by exact_mod_cast hkp
    have h2 : (0:ℝ)<k := by positivity
    have H := mul_le_mul_of_nonneg_left (vb_tail_bound hkp N) (by positivity : 0≤1+(k:ℝ)^2)
    have H' : (1+(k:ℝ)^2)*(k:ℝ)⁻¹ ≤ 2*(k:ℝ) := by
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ h2).2
      nlinarith only [h1,sq_nonneg ((k:ℝ)-1)]
    linarith only [hc,H,H']

theorem vb_interp_sum_upper (k : ℕ) :
    (∑' n, ENNReal.ofReal (vbInterpWeight n k))≤ENNReal.ofReal (3*((k:ℝ)+1)) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>vb_interp_nonneg i k)]
  exact ENNReal.ofReal_le_ofReal (vb_interp_finite_upper N k)

#print axioms vb_interp_le_one
#print axioms vb_interp_le_ratio
#print axioms vb_interp_sum_lower
#print axioms vb_interp_sum_upper
end VirasoroFull
