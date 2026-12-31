import VBFejerCoeffBound
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace VirasoroFull
open VirasoroCollapse
set_option maxHeartbeats 1200000

def vbTail (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, if k ≤ i then ((i:ℝ)+1)⁻¹^2 else 0

theorem vb_tail_small {N k : ℕ} (h : N ≤ k) : vbTail N k=0 := by
  unfold vbTail
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg (not_le_of_gt ((Finset.mem_range.mp hi).trans_le h))]

theorem vb_tail_telescoping {k : ℕ} (hk : 0<k) (N : ℕ) (hN : k ≤ N) :
    vbTail N k≤(k:ℝ)⁻¹-(N:ℝ)⁻¹ := by
  induction N with
  | zero=>omega
  | succ N ih=>
    by_cases H : k ≤ N
    · have h1 := ih H
      have hNp : (0:ℝ)<N := by exact_mod_cast (hk.trans_le H)
      have hstep : ((N:ℝ)+1)⁻¹^2≤(N:ℝ)⁻¹-((N:ℝ)+1)⁻¹ := by
        field_simp [hNp.ne']
        nlinarith only [hNp]
      unfold vbTail at *
      rw [Finset.sum_range_succ,if_pos H]
      push_cast
      linarith
    · have h : N+1=k := by omega
      subst k
      rw [vb_tail_small le_rfl,sub_self]

theorem vb_tail_bound {k : ℕ} (hk : 0<k) (N : ℕ) : vbTail N k≤(k:ℝ)⁻¹ := by
  by_cases H : k ≤ N
  · exact (vb_tail_telescoping hk N H).trans (sub_le_self _ (by positivity))
  · rw [vb_tail_small (by omega)]
    positivity

theorem vb_tail_zero_bound (N : ℕ) : vbTail N 0≤2 := by
  cases N with
  | zero=>simp [vbTail]
  | succ N=>
    have H := vb_tail_bound (by omega : 0<1) (N+1)
    have eq : vbTail (N+1) 0=1+vbTail (N+1) 1 := by
      unfold vbTail
      have H (i : ℕ) : (if 0 ≤ i then ((i:ℝ)+1)⁻¹^2 else 0) =
        (if i=0 then 1 else 0)+(if 1 ≤ i then ((i:ℝ)+1)⁻¹^2 else 0) := by
        cases i <;> simp
      simp_rw [H]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
      simp
    rw [eq]
    norm_num at H
    linarith

theorem vb_peak_coeff_sum {N : ℕ} (hN : 0<N) (k : ℤ) :
    coeff (fun x=>(vbPeak N x:ℂ)) k=(vbHarmonic N:ℂ)⁻¹ *
      ∑ i∈Finset.range N,((i:ℂ)+1)⁻¹*coeff (fun x=>(vbFejer (i+1) x:ℂ)) k := by
  have H : (fun x=>(vbPeak N x:ℂ))=(fun x=>(vbHarmonic N:ℂ)⁻¹*∑ i ∈ Finset.range N,((i:ℂ)+1)⁻¹*(vbFejer (i+1) x:ℂ)) := by
    funext x
    unfold vbPeak
    push_cast
    rfl
  rw [H,coeff_mul_const,vb_coeff_sum (Finset.range N) (fun i x=>((i:ℂ)+1)⁻¹*(vbFejer (i+1) x:ℂ)) (fun i _=>continuous_const.mul (Complex.continuous_ofReal.comp (vb_fejer_smooth (i+1)).continuous))]
  simp_rw [coeff_mul_const]

theorem vb_peak_coeff_bound {N : ℕ} (hN : 0<N) (k : ℤ) :
    ‖coeff (fun x=>(vbPeak N x:ℂ)) k‖≤(vbHarmonic N)⁻¹*vbTail N k.natAbs := by
  rw [vb_peak_coeff_sum hN,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (vb_harmonic_pos hN).le]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (vb_harmonic_pos hN).le)
  apply (norm_sum_le _ _).trans
  unfold vbTail
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  by_cases H : k.natAbs ≤ i
  · rw [if_pos H,norm_inv]
    have H' : ‖(i:ℂ)+1‖=(i:ℝ)+1 := by rw [←Nat.cast_one,←Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    rw [H',pow_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.succ_eq_add_one,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using vb_fejer_coeff_bound (m:=i+1) (by omega) k
  · rw [if_neg H,vb_fejer_coeff_zero (Nat.succ_pos i) (by omega),norm_zero,mul_zero]

theorem vb_peak_coeff_zero {N : ℕ} (hN : 0<N) {k : ℤ} (hk : N ≤ k.natAbs) :
    coeff (fun x=>(vbPeak N x:ℂ)) k=0 := by
  have H := vb_peak_coeff_bound hN k
  rw [vb_tail_small hk,mul_zero] at H
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

#print axioms vb_tail_telescoping
#print axioms vb_tail_bound
#print axioms vb_tail_zero_bound
#print axioms vb_peak_coeff_bound
#print axioms vb_peak_coeff_zero
end VirasoroFull
