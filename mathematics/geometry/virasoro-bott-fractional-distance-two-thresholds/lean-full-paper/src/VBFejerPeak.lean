import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
open Set Filter
open scoped Topology BigOperators ContDiff
noncomputable section
namespace VirasoroFull
set_option maxHeartbeats 1000000

def vbHarmonic (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ((n:ℝ)+1)⁻¹

theorem vb_harmonic_pos {N : ℕ} (hN : 0<N) : 0<vbHarmonic N := by
  unfold vbHarmonic
  have H := Finset.single_le_sum (f:=fun n : ℕ=>((n:ℝ)+1)⁻¹) (fun i _=>by positivity) (Finset.mem_range.mpr hN)
  norm_num at H
  linarith

theorem vb_harmonic_mono : Monotone vbHarmonic := by
  intro m n h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
  intro i _ _
  positivity

theorem vb_harmonic_inf : Tendsto vbHarmonic atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  by_contra! H
  have H' : ∀ n, vbHarmonic n<C := fun n=>by
    by_contra! h
    exact H ((eventually_ge_atTop n).mono fun m hm=>h.trans (vb_harmonic_mono hm))
  have hS : Summable (fun n : ℕ=>((n:ℝ)+1)⁻¹) :=
    summable_of_sum_range_le (fun _=>by positivity) (fun n=>(H' n).le)
  have H'' : Summable (fun n : ℕ=>(n:ℝ)⁻¹) := (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hS)
  have h := (Real.summable_nat_rpow_inv (p:=1)).mp (by simpa using H'')
  linarith

def vbCharacter (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k:ℂ)*Complex.I*(x:ℂ))

theorem vb_character_norm (k : ℤ) (x : ℝ) : ‖vbCharacter k x‖=1 := by
  unfold vbCharacter
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem vb_character_zero (k : ℤ) : vbCharacter k 0=1 := by simp [vbCharacter]

theorem vb_character_periodic (k : ℤ) : Function.Periodic (vbCharacter k) (2*Real.pi) := by
  intro x
  unfold vbCharacter
  rw [show (k:ℂ)*Complex.I*((x+2*Real.pi:ℝ):ℂ) =
    (k:ℂ)*Complex.I*(x:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

def vbFejer (m : ℕ) (x : ℝ) : ℝ :=
  ‖(m:ℂ)⁻¹ * (∑ j ∈ Finset.range m,vbCharacter (j:ℤ) x)‖^2

theorem vb_fejer_nonneg (m : ℕ) (x : ℝ) : 0≤vbFejer m x := sq_nonneg _

theorem vb_fejer_le_one {m : ℕ} (hm : 0<m) (x : ℝ) : vbFejer m x≤1 := by
  have H : ‖∑ j ∈ Finset.range m,vbCharacter (j:ℤ) x‖≤m := by
    calc
      _ ≤ ∑ j ∈ Finset.range m,‖vbCharacter (j:ℤ) x‖ := norm_sum_le _ _
      _ = _ := by simp [vb_character_norm]
  unfold vbFejer
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  rw [←one_pow 2]
  apply (sq_le_sq₀ (by positivity) zero_le_one).2
  calc
    _ ≤ (m:ℝ)⁻¹*m := mul_le_mul_of_nonneg_left H (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hm.ne')

theorem vb_fejer_zero {m : ℕ} (hm : 0<m) : vbFejer m 0=1 := by
  unfold vbFejer
  simp only [vb_character_zero,Finset.sum_const,Finset.card_range,nsmul_one,inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m:ℂ)≠0),norm_one,one_pow]

theorem vb_fejer_periodic (m : ℕ) : Function.Periodic (vbFejer m) (2*Real.pi) := by
  intro x
  unfold vbFejer
  simp_rw [vb_character_periodic _ x]

def vbPeak (N : ℕ) (x : ℝ) : ℝ :=
  (vbHarmonic N)⁻¹ * ∑ n ∈ Finset.range N, ((n:ℝ)+1)⁻¹*vbFejer (n+1) x

theorem vb_peak_nonneg (N : ℕ) (x : ℝ) : 0≤vbPeak N x := by
  unfold vbPeak vbHarmonic
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun i _=>by positivity)) (Finset.sum_nonneg fun i _=>mul_nonneg (by positivity) (vb_fejer_nonneg _ _))

theorem vb_peak_le_one {N : ℕ} (hN : 0<N) (x : ℝ) : vbPeak N x≤1 := by
  unfold vbPeak
  calc
    _ ≤ (vbHarmonic N)⁻¹ * vbHarmonic N := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (vb_harmonic_pos hN).le)
      exact Finset.sum_le_sum fun i _=> by simpa using mul_le_mul_of_nonneg_left (vb_fejer_le_one (Nat.succ_pos i) x) (by positivity : 0≤((i:ℝ)+1)⁻¹)
    _ = 1 := inv_mul_cancel₀ (vb_harmonic_pos hN).ne'

theorem vb_peak_zero {N : ℕ} (hN : 0<N) : vbPeak N 0=1 := by
  unfold vbPeak
  simp_rw [vb_fejer_zero (Nat.succ_pos _),mul_one]
  exact inv_mul_cancel₀ (vb_harmonic_pos hN).ne'

theorem vb_peak_periodic (N : ℕ) : Function.Periodic (vbPeak N) (2*Real.pi) := by
  intro x
  unfold vbPeak
  simp_rw [vb_fejer_periodic _ x]

#print axioms vb_harmonic_inf
#print axioms vb_fejer_le_one
#print axioms vb_fejer_zero
#print axioms vb_peak_nonneg
#print axioms vb_peak_le_one
#print axioms vb_peak_zero
#print axioms vb_peak_periodic
end VirasoroFull
