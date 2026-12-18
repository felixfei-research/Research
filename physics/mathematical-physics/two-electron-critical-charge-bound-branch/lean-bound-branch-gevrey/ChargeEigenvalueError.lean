import ChargeActualResidual
import ChargeWeightedStep
import Mathlib.Algebra.Order.Floor.Semiring
open scoped BigOperators InnerProductSpace
namespace CriticalChargeGevrey

variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem quasimode_overlap_half {φ ψ v : H} (hφ : ‖φ‖=1) (hψ : ‖ψ‖=1)
    (hφψ : ‖φ-ψ‖≤1/4) (hv : ‖v-ψ‖≤1/4) :
    (1:ℝ)/2≤⟪φ,v⟫_ℝ := by
  have h1 := abs_real_inner_le_norm (φ-ψ) ψ
  have h2 := abs_real_inner_le_norm φ (v-ψ)
  rw [hψ,mul_one,inner_sub_left,real_inner_self_eq_norm_sq,hψ] at h1
  rw [hφ,one_mul,inner_sub_right] at h2
  have H1 := (neg_abs_le (⟪φ,ψ⟫_ℝ-(1:ℝ)^2)).trans' (neg_le_neg (h1.trans hφψ))
  have H2 := (neg_abs_le (⟪φ,v⟫_ℝ-⟪φ,ψ⟫_ℝ)).trans' (neg_le_neg (h2.trans hv))
  nlinarith

theorem residual_to_actual_eigenvalue (J A W : D→ₗ[ℝ] H) (U : D)
    (φ : H) {z energy approx : ℝ}
    (hφ : ‖φ‖=1) (hδ : 1/2≤⟪φ,J U⟫_ℝ)
    (hEig : ∀ v : D,⟪φ,A v+z • W v⟫_ℝ = energy*⟪φ,J v⟫_ℝ) :
    |energy-approx| ≤ 2*‖A U+z • W U-approx • J U‖ := by
  let R := A U+z • W U-approx • J U
  have h := abs_real_inner_le_norm φ R
  rw [hφ,one_mul] at h
  have hPair : ⟪φ,R⟫_ℝ = (energy-approx)*⟪φ,J U⟫_ℝ := by
    dsimp [R]
    rw [inner_sub_right,real_inner_smul_right,hEig U]
    ring
  rw [hPair,abs_mul,abs_of_nonneg (show 0≤⟪φ,J U⟫_ℝ by linarith)] at h
  have H₁ := (mul_le_mul_of_nonneg_left hδ (abs_nonneg (energy-approx))).trans h
  change |energy-approx|≤2*‖R‖
  linarith

theorem square_factorial_absorption (n:ℕ) :
    (n:ℝ)^(2*n)≤(Real.exp 1)^(2*n)*(n.factorial:ℝ)^2 := by
  have h := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)^n) (integer_power_le_factorial n) 2
  simpa only [mul_pow,←pow_mul,Nat.mul_comm] using h

theorem actual_ground_state_gevrey_remainder (J A W : D→ₗ[ℝ] H)
    (u : ℕ→D) (e : ℕ→ℝ) (φ : H)
    {z L B M energy : ℝ} (hz : 0≤z) (hL : 0≤L) (hB : 0≤B) (hM : 1≤M)
    (n : ℕ) (hsmall : z*(L*(n:ℝ)^2) ≤ 1/(8*M))
    (hZero : A (u 0)=0)
    (hrec : ∀ j<n,A (u (j+1))+ W (u j)=∑ k∈Finset.range (j+1),e (k+1) • J (u (j-k)))
    (hNorm : ∀ j≤n,‖J (u j)‖≤M*(L*(n:ℝ)^2)^j)
    (hW : ‖W (u n)‖≤B*(L*(n:ℝ)^2)^n)
    (hpair : ∀ i<n,∀ j≤n,|e (i+1)| * ‖J (u j)‖ ≤ B*(L*(n:ℝ)^2)^(i+j))
    (hφ : ‖φ‖=1) (hψ : ‖J (u 0)‖=1) (hφψ : ‖φ-J (u 0)‖≤1/4)
    (hEig : ∀ v : D,⟪φ,A v+z • W v⟫_ℝ = energy*⟪φ,J v⟫_ℝ) :
    |energy-Quasimode.Λ e z n| ≤ 2*B*z*(4*L*(Real.exp 1)^2*z)^n*(n.factorial:ℝ)^2 := by
  have hM0 : 0<M := by linarith
  have hm := (le_div_iff₀ (by positivity : 0<8*M)).1 hsmall
  have hq0 : 0≤z*(L*(n:ℝ)^2) := by positivity
  have hhalf : z*(L*(n:ℝ)^2)≤1/2 := by
    nlinarith [mul_nonneg hq0 (show 0≤M-1 by linarith)]
  have hc := quasimode_close_to_threshold J u hz (by positivity) hM0.le hhalf n hNorm
  have hc' : ‖J (Quasimode.U u z n)-J (u 0)‖≤1/4 := by nlinarith
  have hδ := quasimode_overlap_half hφ hψ hφψ hc'
  have hR := actual_residual_geometric_bound J A W u e hz (by positivity) hB
    (hhalf.trans (by norm_num)) n hZero hrec hW hpair
  have he := residual_to_actual_eigenvalue J A W (Quasimode.U u z n) φ (approx:=Quasimode.Λ e z n) hφ hδ hEig
  refine he.trans ((mul_le_mul_of_nonneg_left hR (by norm_num)).trans ?_)
  have hF := mul_le_mul_of_nonneg_left (square_factorial_absorption n)
    (show 0≤2*B*z*(4*L*z)^n by positivity)
  calc
    2 * (B*z*(4*z*(L*(n:ℝ)^2))^n) = 2*B*z*(4*L*z)^n*(n:ℝ)^(2*n) := by
      rw [show 4*z*(L*(n:ℝ)^2)= (4*L*z)*(n:ℝ)^2 by ring,mul_pow,pow_mul]; ring
    _ ≤ (2*B*z*(4*L*z)^n)*((Real.exp 1)^(2*n)*(n.factorial:ℝ)^2) := hF
    _ = _ := by
      rw [show 4*L*(Real.exp 1)^2*z=(4*L*z)*(Real.exp 1)^2 by ring,mul_pow,pow_mul]
      ring

end CriticalChargeGevrey
