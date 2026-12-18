import WiredProjection
open Set Filter Topology Submodule
open scoped ENNReal InnerProductSpace
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V]

noncomputable def variationalGain (ε : ℝ) (y : L2 E) (z : L2 V × L2 E) : ℝ :=
  2*⟪y,z.2⟫_ℝ-ε*‖z.1‖^2-‖z.2‖^2

theorem regularized_quadratic (N : Network V E) {ε : ℝ} (hε : 0<ε) (y : L2 E) :
    ⟪y,regularized N ε y⟫_ℝ =
      ε*‖regularizedPotential N ε y‖^2+‖regularized N ε y‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    (true_weak_shifted_inverse N hε y _ (actual_regularized_pair N ε y)).symm

theorem regularized_contraction (N : Network V E) {ε : ℝ} (hε : 0<ε) (y : L2 E) :
    0≤⟪y,regularized N ε y⟫_ℝ ∧ ‖regularized N ε y‖≤‖y‖ := by
  have hq := regularized_quadratic N hε y
  have hps : 0≤ε*‖regularizedPotential N ε y‖^2 := by positivity
  refine ⟨by nlinarith [norm_nonneg (regularized N ε y)],?_⟩
  have hCS := real_inner_le_norm y (regularized N ε y)
  by_contra hh
  have hp : 0<‖regularized N ε y‖:=(norm_nonneg y).trans_lt (not_le.mp hh)
  have hab := mul_lt_mul_of_pos_right (not_le.mp hh) hp
  nlinarith

theorem variational_gain_bound (N : Network V E) {ε : ℝ} (hε : 0<ε) (y : L2 E)
    (z : L2 V×L2 E) (hz : z∈graph N) :
    variationalGain ε y z≤⟪y,regularized N ε y⟫_ℝ := by
  have h1 := true_weak_shifted_inverse N hε y z hz
  have h2 := regularized_quadratic N hε y
  have En : 0≤ε*‖regularizedPotential N ε y-z.1‖^2+
      ‖regularized N ε y-z.2‖^2 := by positivity
  rw [norm_sub_sq_real,norm_sub_sq_real] at En
  unfold variationalGain
  nlinarith

theorem quadratic_regularization_monotone (N : Network V E) {ε η : ℝ} (hε : 0<ε) (hE : ε≤η)
    (y : L2 E) : ⟪y,regularized N η y⟫_ℝ ≤ ⟪y,regularized N ε y⟫_ℝ := by
  let z := (regularizedPotential N η y,regularized N η y)
  have hz : z∈graph N := actual_regularized_pair N η y
  have h := variational_gain_bound N hε y z hz
  have hq := regularized_quadratic N (hε.trans_le hE) y
  change variationalGain ε y z ≤ ⟪y,regularized N ε y⟫_ℝ at h
  unfold variationalGain z at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) (sq_nonneg ‖regularizedPotential N η y‖)]

end WiredTransfer
