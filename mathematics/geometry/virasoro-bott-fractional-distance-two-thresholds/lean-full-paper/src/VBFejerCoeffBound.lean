import VBFejerFourier
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace VirasoroFull
open VirasoroCollapse
set_option maxHeartbeats 1200000

def vbCoeffCount (m : ℕ) (k : ℤ) : ℕ :=
  ∑ i ∈ Finset.range m, ((Finset.range m).filter (fun j : ℕ=>(i:ℤ)-(j:ℤ)=k)).card

theorem vb_coeff_count_le (m : ℕ) (k : ℤ) : vbCoeffCount m k≤m := by
  unfold vbCoeffCount
  calc
    _ ≤ ∑ i∈Finset.range m,(1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.card_le_one.mpr
      intro j hj l hl
      have H := (Finset.mem_filter.mp hj).2
      have H' := (Finset.mem_filter.mp hl).2
      omega
    _ = _ := by simp

theorem vb_coeff_count_zero {m : ℕ} {k : ℤ} (hk : m≤k.natAbs) : vbCoeffCount m k=0 := by
  unfold vbCoeffCount
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have h1 := Finset.mem_range.mp hi
  have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have h3 := (Finset.mem_filter.mp hj).2
  omega

theorem vb_coeff_fejer_count {m : ℕ} (hm : 0<m) (k : ℤ) :
    coeff (fun x=>(vbFejer m x:ℂ)) k=(m:ℂ)⁻¹^2*(vbCoeffCount m k:ℂ) := by
  rw [vb_coeff_fejer hm]
  congr 1
  unfold vbCoeffCount
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter]
  simp

theorem vb_fejer_coeff_bound {m : ℕ} (hm : 0<m) (k : ℤ) :
    ‖coeff (fun x=>(vbFejer m x:ℂ)) k‖≤(m:ℝ)⁻¹ := by
  rw [vb_coeff_fejer_count hm,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ)⁻¹^2*m := mul_le_mul_of_nonneg_left (by exact_mod_cast vb_coeff_count_le m k) (by positivity)
    _ = _ := by field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']

theorem vb_fejer_coeff_zero {m : ℕ} (hm : 0<m) {k : ℤ} (hk : m≤k.natAbs) :
    coeff (fun x=>(vbFejer m x:ℂ)) k=0 := by
  rw [vb_coeff_fejer_count hm,vb_coeff_count_zero hk,Nat.cast_zero,mul_zero]

#print axioms vb_coeff_count_le
#print axioms vb_coeff_count_zero
#print axioms vb_fejer_coeff_bound
#print axioms vb_fejer_coeff_zero
end VirasoroFull
