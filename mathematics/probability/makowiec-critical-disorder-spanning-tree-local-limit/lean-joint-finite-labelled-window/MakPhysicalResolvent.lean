import MakPhysicalStep
open Finset
namespace MakWindow
variable {V : Type*} [DecidableEq V]

noncomputable def BoundedConductances.laplacian (N : BoundedConductances V) :
    L2 V →L[ℝ] L2 V :=
  N.D • (1 : L2 V →L[ℝ] L2 V) - (N.D+1) • (N.step (by norm_num : (0:ℝ)<1)).operator

theorem BoundedConductances.step_apply_energy (N : BoundedConductances V)
    {ε : ℝ} (hε : 0<ε) (f : L2 V) (i : V) :
    (N.D+ε) * (((N.step hε).operator) f i) =
      N.D * f i - ∑ j ∈ N.nbr i, N.c i j * (f i-f j) := by
  classical
  have hDen : N.D+ε ≠ 0 := (add_pos_of_nonneg_of_pos N.D_nonneg hε).ne'
  change (N.D+ε) * (∑ j ∈ insert i (N.nbr i), N.w ε i j * f j) = _
  rw [mul_sum]
  have h (j : V) : (N.D+ε) * (N.w ε i j * f j) =
      N.c i j * f j + (if i=j then N.D - ∑ k ∈ N.nbr i, N.c i k else 0) * f j := by
    unfold BoundedConductances.w
    field_simp
    <;> ring
  simp_rw [h, sum_add_distrib]
  have h' : ∑ j ∈ insert i (N.nbr i), N.c i j * f j = ∑ j ∈ N.nbr i, N.c i j * f j :=
    (sum_subset (subset_insert _ _) (fun j _ hj => by simp [N.zeroOutside i j hj])).symm
  rw [h']
  have hδ : ∑ j ∈ insert i (N.nbr i),
      (if i = j then N.D - ∑ k ∈ N.nbr i, N.c i k else 0) * f j =
      (N.D-(∑ k ∈ N.nbr i, N.c i k))*f i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hδ]
  simp_rw [mul_sub, sum_sub_distrib, ←sum_mul]
  ring

theorem BoundedConductances.laplacian_apply (N : BoundedConductances V) (f : L2 V) (i : V) :
    N.laplacian f i = ∑ j ∈ N.nbr i, N.c i j * (f i - f j) := by
  change N.D*f i - (N.D+1)*((N.step (by norm_num : (0:ℝ)<1)).operator f i) = _
  rw [N.step_apply_energy (by norm_num : (0:ℝ)<1)]
  ring

theorem BoundedConductances.laplacian_shift (N : BoundedConductances V)
    {ε : ℝ} (hε : 0<ε) :
    N.laplacian + ε • (1 : L2 V →L[ℝ] L2 V) =
       (N.D+ε) • (1-(N.step hε).operator) := by
  ext f i
  change N.laplacian f i + ε*f i = (N.D+ε)*(f i-((N.step hε).operator f i))
  rw [N.laplacian_apply, mul_sub, N.step_apply_energy hε]
  ring

noncomputable def BoundedConductances.resolvent (N : BoundedConductances V)
    {ε : ℝ} (hε : 0<ε) : L2 V →L[ℝ] L2 V :=
    (N.D+ε)⁻¹ • Ring.inverse (1-(N.step hε).operator)

theorem BoundedConductances.resolvent_left (N : BoundedConductances V)
    {ε : ℝ} (hε : 0<ε) :
    (N.laplacian + ε • 1) * N.resolvent hε = 1 := by
  unfold BoundedConductances.resolvent
  rw [N.laplacian_shift hε]
  let X : L2 V →L[ℝ] L2 V := 1-(N.step hε).operator
  change ((N.D+ε) • X) * ((N.D+ε)⁻¹ • Ring.inverse X) = 1
  have hX : IsUnit X := isUnit_one_sub_of_norm_lt_one (N.step_strict hε)
  have he := Ring.mul_inverse_cancel X hX
  have hz (f : L2 V) : X (Ring.inverse X f) = f :=
    congrArg (fun A : L2 V →L[ℝ] L2 V => A f) he
  ext f i
  change (N.D+ε)*((X ((N.D+ε)⁻¹ • Ring.inverse X f)) i) = f i
  rw [map_smul]
  change (N.D+ε)*((N.D+ε)⁻¹*(X (Ring.inverse X f) i)) = f i
  rw [hz, ← mul_assoc, mul_inv_cancel₀ (add_pos_of_nonneg_of_pos N.D_nonneg hε).ne', one_mul]

theorem BoundedConductances.resolvent_poly [Nontrivial (L2 V)] (N : BoundedConductances V)
    {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    ‖N.resolvent hε - (N.D+ε)⁻¹ • ∑ j ∈ range m, (N.step hε).operator^j‖ ≤
      (N.D+ε)⁻¹ * ((N.D/(N.D+ε))^m / (1-N.D/(N.D+ε))) := by
  have hDen : 0 < N.D+ε := add_pos_of_nonneg_of_pos N.D_nonneg hε
  unfold BoundedConductances.resolvent
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDen)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDen.le)
  apply polynomial_inverse_bound _ _
  · exact (div_lt_iff₀ hDen).mpr (by linarith)
  · exact (N.step hε).operator_norm
end MakWindow
