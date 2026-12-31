import VBFejerTail
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace VirasoroFull
open VirasoroCollapse
set_option maxHeartbeats 1200000

theorem vb_critical_weight (k : ℤ) (hk : 0<k.natAbs) :
    coeffWeight (1/2) k ≤ 2*(k.natAbs:ℝ) := by
  unfold coeffWeight
  rw [← Real.sqrt_eq_rpow]
  have hab : ((k.natAbs:ℕ):ℝ)=|(k:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hp : (1:ℝ)≤k.natAbs := by exact_mod_cast hk
  rw [hab] at hp ⊢
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · rw [mul_pow, sq_abs]
    nlinarith only [hp, sq_nonneg (|(k:ℝ)|-1), sq_abs (k:ℝ)]

theorem vb_peak_weighted_bound {N : ℕ} (hN : 0<N) (k : ℤ) :
    coeffWeight (1/2) k * ‖coeff (fun x=>(vbPeak N x:ℂ)) k‖^2 ≤
      (if k=0 then 4*(vbHarmonic N)⁻¹^2 else 2*(vbHarmonic N)⁻¹^2*(k.natAbs:ℝ)⁻¹) := by
  have hH : 0≤(vbHarmonic N)⁻¹ := inv_nonneg.mpr (vb_harmonic_pos hN).le
  have hc := vb_peak_coeff_bound hN k
  by_cases hk : k=0
  · subst k
    rw [if_pos rfl]
    have hh := mul_le_mul_of_nonneg_left (vb_tail_zero_bound N) hH
    have hb : ‖coeff (fun x=>(vbPeak N x:ℂ)) 0‖≤(vbHarmonic N)⁻¹*2 := hc.trans hh
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have h0 : coeffWeight (1/2) 0=1 := by simp [coeffWeight]
    rw [h0,one_mul]
    nlinarith only [hs]
  · rw [if_neg hk]
    have hn : 0<k.natAbs := by omega
    have hn' : 0<(k.natAbs:ℝ) := by exact_mod_cast hn
    have hb := hc.trans (mul_le_mul_of_nonneg_left (vb_tail_bound hn N) hH)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    calc
      _ ≤ (2*(k.natAbs:ℝ))*((vbHarmonic N)⁻¹*(k.natAbs:ℝ)⁻¹)^2 :=
        mul_le_mul (vb_critical_weight k hn) hs (sq_nonneg _) (by positivity)
      _ = _ := by field_simp

theorem vb_critical_norm_bound (N : ℕ) :
    normSq (1/2) (fun x=>(vbPeak (N+1) x:ℂ)) ≤
      ENNReal.ofReal (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹) := by
  let F : ℤ → ℝ := fun k => coeffWeight (1/2) k * ‖coeff (fun x=>(vbPeak (N+1) x:ℂ)) k‖^2
  have hF (k : ℤ) : 0≤F k := by unfold F coeffWeight; positivity
  have hZ (k : ℤ) (hk : N+1 ≤ k.natAbs) : F k=0 := by simp [F,vb_peak_coeff_zero (Nat.succ_pos N) hk]
  have hB (k : ℤ) := vb_peak_weighted_bound (Nat.succ_pos N) k
  let H := (vbHarmonic (N+1))⁻¹
  have hH : 0≤H := inv_nonneg.mpr (vb_harmonic_pos (Nat.succ_pos N)).le
  change (∑' k : ℤ, ENNReal.ofReal (F k)) ≤ ENNReal.ofReal (4*H^2+4*H)
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq (fun k => ENNReal.ofReal (F k))]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' n:ℕ, ENNReal.ofReal (F (Int.ofNat n))) + (∑' n:ℕ, ENNReal.ofReal (F (Int.negSucc n))) ≤ _
  rw [tsum_eq_sum (s:=Finset.range (N+1)),tsum_eq_sum (s:=Finset.range (N+1))]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hF _),← ENNReal.ofReal_sum_of_nonneg (fun i _ => hF _),← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _=>hF _) (Finset.sum_nonneg fun _ _=>hF _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_range_succ']
    have hp : ∑ n ∈ Finset.range N,F (Int.ofNat (n+1)) ≤ 2*H^2*vbHarmonic (N+1) := by
      calc
        _ ≤ ∑ i ∈ Finset.range N, 2*H^2*((i:ℝ)+1)⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          have h := hB (Int.ofNat (i+1))
          have hn : Int.ofNat (i+1) ≠ 0 := by change ((i+1:ℕ):ℤ) ≠ 0; exact_mod_cast Nat.succ_ne_zero i
          rw [if_neg hn] at h
          change F (Int.ofNat (i+1)) ≤ 2*H^2*((i:ℝ)+1)⁻¹
          convert h using 2 <;> simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          unfold vbHarmonic
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.sum_range_succ]
          exact le_add_of_nonneg_right (by positivity)
    have hm : ∑ n ∈ Finset.range (N+1),F (Int.negSucc n) ≤ 2*H^2*vbHarmonic (N+1) := by
      rw [show 2*H^2*vbHarmonic (N+1)=∑ n ∈ Finset.range (N+1),2*H^2*((n:ℝ)+1)⁻¹ by simp [vbHarmonic,Finset.mul_sum]]
      apply Finset.sum_le_sum
      intro i hi
      simpa [F,H,Int.natAbs_negSucc] using hB (Int.negSucc i)
    have h0 : F (Int.ofNat 0) ≤ 4*H^2 := by simpa [F,H] using hB 0
    have hmul : H^2*vbHarmonic (N+1)=H := by dsimp [H]; field_simp [(vb_harmonic_pos (Nat.succ_pos N)).ne']
    rw [mul_assoc,hmul] at hp hm
    linarith
  · intro n hn
    rw [hZ _ (by simp only [Finset.mem_range,not_lt] at hn; simp; omega),ENNReal.ofReal_zero]
  · intro n hn
    rw [hZ _ (by simp only [Finset.mem_range,not_lt] at hn; simp; omega),ENNReal.ofReal_zero]

#print axioms vb_critical_weight
#print axioms vb_peak_weighted_bound
#print axioms vb_critical_norm_bound
end VirasoroFull
