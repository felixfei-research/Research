import MakRootPolynomial

open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
variable {V : Type*} [DecidableEq V]

theorem resolvent_bilinear_poly_bound [Nontrivial (L2 V)]
    (N : BoundedConductances V) {ε : ℝ} (hε : 0<ε)
    (x y : L2 V) (m : ℕ) :
    |⟪x, N.resolvent hε y⟫_ℝ -
      (N.D+ε)⁻¹*∑ j∈range m, ⟪x, (((N.step hε).operator)^j) y⟫_ℝ| ≤
      ‖x‖*‖y‖*((N.D+ε)⁻¹ * ((N.D/(N.D+ε))^m / (1-N.D/(N.D+ε)))) := by
  let T : L2 V →L[ℝ] L2 V :=
    N.resolvent hε - (N.D+ε)⁻¹ • ∑ j∈range m, ((N.step hε).operator)^j
  have hnorm : ‖T‖ ≤ _ := N.resolvent_poly hε m
  have heq : ⟪x, T y⟫_ℝ = ⟪x, N.resolvent hε y⟫_ℝ -
      (N.D+ε)⁻¹*∑ j∈range m, ⟪x, (((N.step hε).operator)^j) y⟫_ℝ := by
    unfold T
    simp [inner_sub_right, real_inner_smul_right, inner_sum]
  rw [← heq]
  calc
    _ ≤ ‖x‖*‖T y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖*(‖T‖*‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖x‖*‖y‖*‖T‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem bounded_bilinear_resolvent_tendsto [Nontrivial (L2 V)]
    (N : ℕ → BoundedConductances V) (N₀ : BoundedConductances V)
    (D : ℝ) (hD : ∀ n, (N n).D=D) (hD₀ : N₀.D=D)
    {ε : ℝ} (hε : 0<ε)
    (x y : ℕ → L2 V) (x₀ y₀ : L2 V)
    (C : ℝ) (hC : 0≤C) (hb : ∀ n, ‖x n‖*‖y n‖ ≤ C) (hb₀ : ‖x₀‖*‖y₀‖ ≤ C)
    (hp : ∀ j : ℕ, Tendsto (fun n => ⟪x n, ((((N n).step hε).operator)^j) (y n)⟫_ℝ)
      atTop (nhds ⟪x₀, (((N₀.step hε).operator)^j) y₀⟫_ℝ)) :
    Tendsto (fun n => ⟪x n, (N n).resolvent hε (y n)⟫_ℝ) atTop
      (nhds ⟪x₀, N₀.resolvent hε y₀⟫_ℝ) := by
  apply tendsto_of_two_deletion_errors
    (truncated := fun m n => (D+ε)⁻¹ * ∑ j∈range m,
      ⟪x n, ((((N n).step hε).operator)^j) (y n)⟫_ℝ)
    (limTruncated := fun m => (D+ε)⁻¹ * ∑ j∈range m,
      ⟪x₀, (((N₀.step hε).operator)^j) y₀⟫_ℝ)
  · intro m
    exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => hp j)
  · intro δ hδ
    have hDnonneg : 0 ≤ D := by rw [← hD₀]; exact N₀.D_nonneg
    have hq : D/(D+ε) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hq0 : 0 ≤ D/(D+ε) := by positivity
    let B (m : ℕ) := (D+ε)⁻¹ * ((D/(D+ε))^m / (1-D/(D+ε)))
    have hB (m) : 0 ≤ B m := by
      unfold B
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (div_nonneg (pow_nonneg hq0 _) (sub_nonneg.mpr hq.le))
    have hlim : Tendsto (fun m : ℕ => C*B m) atTop (𝓝 0) := by
      convert tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).div_const (1-D/(D+ε)))) using 1
      simp
    obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    refine ⟨m,?_ , Eventually.of_forall fun n => ?_⟩
    · rw [abs_sub_comm]
      exact le_trans (by simpa only [hD₀,B] using resolvent_bilinear_poly_bound N₀ hε x₀ y₀ m)
        ((mul_le_mul_of_nonneg_right hb₀ (hB m)).trans hm.le)
    · exact le_trans (by simpa only [hD n,B] using resolvent_bilinear_poly_bound (N n) hε (x n) (y n) m)
        ((mul_le_mul_of_nonneg_right (hb n) (hB m)).trans hm.le)
end MakWindow
