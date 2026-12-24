import BOActualHardyDomainContinuous

/-! Actual bounded Fourier diagonal operators on the actual Hardy
Hilbert space. Construct their L² classes through the genuine
Hilbert basis, prove coefficient identity and operator-norm bound. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "H" => actualHardySpace T
local notation "l2" => lp (fun _n:ℕ=>ℂ) 2

theorem actual_hardy_diagonal_mem (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C) (f:H):
    Memℓp (fun n=>q n*actualHardyCoefficient T f n) 2 := by
  apply (memℓp_gen_iff (by norm_num:0<(2:ℝ≥0∞).toReal)).mpr
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,norm_mul,mul_pow]
  have hs:Summable (fun n=>C^2*‖actualHardyCoefficient T f n‖^2):=(actual_hardy_coefficient_square_summable T f).mul_left _
  exact hs.of_nonneg_of_le (fun _=>by positivity) fun n=>mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) (sq_nonneg _)

def actualHardyDiagonalLinear (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C):H→ₗ[ℂ]H where
  toFun f:=(actualHardyHilbertBasis T).repr.symm
    (⟨fun n=>q n*actualHardyCoefficient T f n,actual_hardy_diagonal_mem T q C hC hb f⟩:l2)
  map_add' f g:=by
    apply (actualHardyHilbertBasis T).repr.injective
    rw [map_add]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext n
    change q n*actualHardyCoefficient T (f+g) n=q n*actualHardyCoefficient T f n+q n*actualHardyCoefficient T g n
    simp [actualHardyCoefficient,inner_add_right,mul_add]
  map_smul' c f:=by
    apply (actualHardyHilbertBasis T).repr.injective
    rw [map_smul]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext n
    change q n*actualHardyCoefficient T (c • f) n=c*(q n*actualHardyCoefficient T f n)
    simp [actualHardyCoefficient,inner_smul_right,mul_left_comm]

theorem actual_hardy_diagonal_linear_coefficient (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C) (f:H) (n:ℕ):
    actualHardyCoefficient T (actualHardyDiagonalLinear T q C hC hb f) n=q n*actualHardyCoefficient T f n := by
  rw [←actual_hardy_repr_coefficient T]
  change (actualHardyHilbertBasis T).repr ((actualHardyHilbertBasis T).repr.symm _) n=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem actual_hardy_diagonal_linear_bound (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C) (f:H):
    ‖actualHardyDiagonalLinear T q C hC hb f‖≤C*‖f‖ := by
  let g:=actualHardyDiagonalLinear T q C hC hb f
  have hs: (∑' n,‖actualHardyCoefficient T g n‖^2)≤∑' n,C^2*‖actualHardyCoefficient T f n‖^2:=by
    apply (actual_hardy_coefficient_square_summable T g).tsum_le_tsum _
      ((actual_hardy_coefficient_square_summable T f).mul_left _)
    intro n
    simp only [g,actual_hardy_diagonal_linear_coefficient T,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) (sq_nonneg _)
  rw [actual_hardy_parseval_norm T,tsum_mul_left,actual_hardy_parseval_norm T] at hs
  change ‖g‖≤C*‖f‖
  nlinarith [norm_nonneg g,norm_nonneg f,mul_nonneg hC (norm_nonneg f)]

def actualHardyBoundedDiagonal (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C):H→L[ℂ]H:=
  (actualHardyDiagonalLinear T q C hC hb).mkContinuous C (actual_hardy_diagonal_linear_bound T q C hC hb)

theorem actual_hardy_bounded_diagonal_coefficient (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C) (f:H) (n:ℕ):
    actualHardyCoefficient T (actualHardyBoundedDiagonal T q C hC hb f) n=q n*actualHardyCoefficient T f n :=
  actual_hardy_diagonal_linear_coefficient T q C hC hb f n

theorem actual_hardy_bounded_diagonal_opNorm (q:ℕ→ℂ) (C:ℝ) (hC:0≤C) (hb:∀ n,‖q n‖≤C):
    ‖actualHardyBoundedDiagonal T q C hC hb‖≤C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (actual_hardy_diagonal_linear_bound T q C hC hb)

#print axioms BOActual.actual_hardy_diagonal_mem
#print axioms BOActual.actualHardyDiagonalLinear
#print axioms BOActual.actual_hardy_diagonal_linear_coefficient
#print axioms BOActual.actual_hardy_diagonal_linear_bound
#print axioms BOActual.actualHardyBoundedDiagonal
#print axioms BOActual.actual_hardy_bounded_diagonal_coefficient
#print axioms BOActual.actual_hardy_bounded_diagonal_opNorm
end BOActual
