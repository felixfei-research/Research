import AcousticR2ActualCollisionSpectrum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Normed

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped InnerProductSpace

namespace AcousticR2

section Schur
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

abbrev EndR (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] Y

/-- B = I - θ Q11, in the *sign-averaged* two-mode projected equations. -/
def schurBlock (Q11 : EndR Y) : EndR Y := 1-theta • Q11

def schurInverse (Q11 : EndR Y) : EndR Y :=
  ∑' n : ℕ, (theta • Q11)^n

theorem schur_series_norm (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1) :
    ‖theta • Q11‖ < 1 := by
  calc
    ‖theta • Q11‖ ≤ ‖theta‖*‖Q11‖ := (norm_smul theta Q11).le
    _ ≤ ‖theta‖*1 := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
    _ < 1 := by simpa only [mul_one, Real.norm_eq_abs] using
      (abs_lt.mpr ⟨theta_bounds.1,by linarith only [theta_bounds.2]⟩ : |theta| < 1)

/-- The inverse is derived by a convergent series, not supplied as an auxiliary hypothesis. -/
theorem schurInverse_right (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1) (x : Y) :
    schurBlock Q11 (schurInverse Q11 x) = x := by
  have hm : schurBlock Q11*schurInverse Q11 = 1 :=
    mul_neg_geom_series (theta • Q11) (schur_series_norm Q11 hQ)
  change (schurBlock Q11*schurInverse Q11) x = x
  rw [hm] <;> rfl

theorem schurInverse_left (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1) (x : Y) :
    schurInverse Q11 (schurBlock Q11 x) = x := by
  have hm : schurInverse Q11*schurBlock Q11 = 1 :=
    geom_series_mul_neg (theta • Q11) (schur_series_norm Q11 hQ)
  change (schurInverse Q11*schurBlock Q11) x = x
  rw [hm] <;> rfl

theorem schurBlock_coercive (Q11 : EndR Y) (hPos : ∀ x, 0 ≤ ⟪x, Q11 x⟫_ℝ) (x : Y) :
    ‖x‖^2 ≤ ⟪x, schurBlock Q11 x⟫_ℝ := by
  change ‖x‖^2 ≤ ⟪x, x-theta • Q11 x⟫_ℝ
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [mul_nonpos_of_nonpos_of_nonneg theta_bounds.2.le (hPos x)]

theorem schurInverse_contracts (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1)
    (hPos : ∀ x, 0 ≤ ⟪x, Q11 x⟫_ℝ) (y : Y) : ‖schurInverse Q11 y‖ ≤ ‖y‖ := by
  let x := schurInverse Q11 y
  change ‖x‖ ≤ ‖y‖
  have he : schurBlock Q11 x = y := schurInverse_right Q11 hQ y
  have hx : ‖x‖^2 ≤ ‖x‖*‖y‖ := by
    calc
      ‖x‖^2 ≤ ⟪x,schurBlock Q11 x⟫_ℝ := schurBlock_coercive Q11 hPos x
      _ ≤ ‖x‖*‖y‖ := by rw [he]; exact real_inner_le_norm x y
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg y
  · by_contra! hxy
    have hmul := mul_lt_mul_of_pos_left hxy h
    nlinarith only [hx,hmul]

theorem schurInverse_norm_le_one (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1)
    (hPos : ∀ x, 0 ≤ ⟪x, Q11 x⟫_ℝ) :
    ‖schurInverse Q11‖ ≤ 1 := by
  apply (schurInverse Q11).opNorm_le_bound (by norm_num)
  intro y
  simpa only [one_mul] using schurInverse_contracts Q11 hQ hPos y

theorem schurInverse_inner_pos (Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1)
    (hPos : ∀ x, 0 ≤ ⟪x, Q11 x⟫_ℝ) (y : Y) :
    0 ≤ ⟪y, schurInverse Q11 y⟫_ℝ := by
  let x := schurInverse Q11 y
  have he : schurBlock Q11 x = y := schurInverse_right Q11 hQ y
  change 0 ≤ ⟪y,x⟫_ℝ
  calc
    0 ≤ ‖x‖^2 := sq_nonneg _
    _ ≤ ⟪x,schurBlock Q11 x⟫_ℝ := schurBlock_coercive Q11 hPos x
    _ = ⟪x,y⟫_ℝ := by rw [he]
    _ = ⟪y,x⟫_ℝ := real_inner_comm _ _

/-- The original correction -ε^(-3/2) θ Q01 B⁻¹ Q10, with alpha denoting ε^(-3/2). -/
def schurCorrection (alpha : ℝ) (Q01 Q10 Q11 : EndR Y) : EndR Y :=
  (-(alpha*theta)) • (Q01*schurInverse Q11*Q10)

def effective (alpha : ℝ) (Q00 Q01 Q10 Q11 : EndR Y) : EndR Y :=
  alpha • (1-Q00) + schurCorrection alpha Q01 Q10 Q11

theorem schurCorrection_inequalities (alpha : ℝ) (ha : 0 ≤ alpha) (Q01 Q10 Q11 : EndR Y)
    (hQ : ‖Q11‖ ≤ 1) (hPos : ∀ x, 0 ≤ ⟪x,Q11 x⟫_ℝ)
    (hAdj : ∀ x y, ⟪x,Q01 y⟫_ℝ = ⟪Q10 x,y⟫_ℝ) (x : Y) :
    0 ≤ ⟪x,schurCorrection alpha Q01 Q10 Q11 x⟫_ℝ ∧
      ⟪x,schurCorrection alpha Q01 Q10 Q11 x⟫_ℝ ≤ (-(alpha*theta))*‖Q10 x‖^2 := by
  let y := Q10 x
  have hcoef : 0 ≤ -(alpha*theta) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha theta_bounds.2.le)
  have his : ⟪x,schurCorrection alpha Q01 Q10 Q11 x⟫_ℝ =
      (-(alpha*theta))*⟪y,schurInverse Q11 y⟫_ℝ := by
    change ⟪x, (-(alpha*theta)) • Q01 (schurInverse Q11 y)⟫_ℝ = _
    rw [real_inner_smul_right, hAdj]
  rw [his]
  refine ⟨mul_nonneg hcoef (schurInverse_inner_pos Q11 hQ hPos y), ?_⟩
  apply mul_le_mul_of_nonneg_left _ hcoef
  calc
    _ ≤ ‖y‖*‖schurInverse Q11 y‖ := real_inner_le_norm _ _
    _ ≤ ‖y‖*‖y‖ := mul_le_mul_of_nonneg_left (schurInverse_contracts Q11 hQ hPos y) (norm_nonneg _)
    _ = _ := (pow_two _).symm

/-- Exact elimination of the nonconstant collision mode, including its source contribution. -/
theorem eliminate_second_mode (alpha : ℝ) (Q00 Q01 Q10 Q11 : EndR Y) (hQ : ‖Q11‖ ≤ 1)
    (u w s₀ s₁ : Y)
    (h₁ : u = s₀ + Q00 u + Q01 w)
    (h₂ : w = theta • (s₁+Q10 u+Q11 w)) :
    effective alpha Q00 Q01 Q10 Q11 u =
      alpha • s₀ + (alpha*theta) • Q01 (schurInverse Q11 s₁) := by
  have hB : schurBlock Q11 w = theta • (s₁+Q10 u) := by
    change w-theta • Q11 w = theta • (s₁+Q10 u)
    exact sub_eq_iff_eq_add.mpr (by simpa only [smul_add] using h₂)
  have hw : w = theta • (schurInverse Q11 s₁ + schurInverse Q11 (Q10 u)) := calc
    w = schurInverse Q11 (schurBlock Q11 w) := (schurInverse_left Q11 hQ w).symm
    _ = _ := by rw [hB, map_smul, map_add]
  have hu : u-Q00 u = s₀+Q01 w := sub_eq_iff_eq_add.mpr (by
    calc
      u = s₀+Q00 u+Q01 w := h₁
      _ = (s₀+Q01 w)+Q00 u := by abel)
  change alpha • (u-Q00 u) + (-(alpha*theta)) • Q01 (schurInverse Q11 (Q10 u)) = _
  rw [hu, hw]
  simp only [map_smul, map_add, smul_add, smul_smul, neg_smul]
  abel

end Schur
end AcousticR2

#print axioms AcousticR2.circleMean_inv_one_add_two_z
#print axioms AcousticR2.kernelW_row_mean
#print axioms AcousticR2.collisionAction_kernel
#print axioms AcousticR2.theta_eq_neg_variance
#print axioms AcousticR2.collisionAction_mode
#print axioms AcousticR2.schurInverse_norm_le_one
#print axioms AcousticR2.schurCorrection_inequalities
#print axioms AcousticR2.eliminate_second_mode
