import BOActualHardyBoundedDiagonal

/-! The actual nonreal resolvent of dD on the weighted Hardy
domain, by explicit Fourier diagonal. True left and right inverse
identities, imaginary resolvent bound and uniform high-imaginary
derivative bound. No unbounded spectral theorem is assumed. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T

theorem actual_hardy_coeff_ext (f g:H) (h:∀ n,actualHardyCoefficient T f n=actualHardyCoefficient T g n):f=g := by
  apply (actualHardyHilbertBasis T).repr.injective
  apply lp.ext
  funext n
  simpa only [actual_hardy_repr_coefficient T] using h n

def actualScaledDResolventSymbol (d:ℝ) (z:ℂ) (n:ℕ):ℂ:=((d:ℂ)*(n:ℂ)-z)⁻¹

theorem actual_scaled_D_denom_bound (d:ℝ) (z:ℂ) (n:ℕ):
    |z.im|≤‖(d:ℂ)*(n:ℂ)-z‖ := by
  have h:=Complex.abs_im_le_norm ((d:ℂ)*(n:ℂ)-z)
  simpa [Complex.mul_im] using h

theorem actual_scaled_D_denom_ne (d:ℝ) (z:ℂ) (hz:z.im≠0) (n:ℕ):
    (d:ℂ)*(n:ℂ)-z≠0 := by
  intro h
  have hn:=actual_scaled_D_denom_bound d z n
  rw [h,norm_zero] at hn
  exact (abs_pos.mpr hz).not_ge hn

theorem actual_scaled_D_resolvent_symbol_bound (d:ℝ) (z:ℂ) (hz:z.im≠0) (n:ℕ):
    ‖actualScaledDResolventSymbol d z n‖≤1/|z.im| := by
  rw [actualScaledDResolventSymbol,norm_inv,one_div]
  exact (inv_le_inv₀ ((abs_pos.mpr hz).trans_le (actual_scaled_D_denom_bound d z n)) (abs_pos.mpr hz)).mpr
    (actual_scaled_D_denom_bound d z n)

def actualScaledDResolvent (d:ℝ) (z:ℂ) (hz:z.im≠0):H→L[ℂ]H:=
  actualHardyBoundedDiagonal T (actualScaledDResolventSymbol d z) (1/|z.im|) (by positivity)
    (actual_scaled_D_resolvent_symbol_bound d z hz)

theorem actual_scaled_D_resolvent_coeff (d:ℝ) (z:ℂ) (hz:z.im≠0) (f:H) (n:ℕ):
    actualHardyCoefficient T (actualScaledDResolvent T d z hz f) n=
      actualScaledDResolventSymbol d z n*actualHardyCoefficient T f n:=
  actual_hardy_bounded_diagonal_coefficient T _ _ _ _ f n

theorem actual_scaled_D_resolvent_opNorm (d:ℝ) (z:ℂ) (hz:z.im≠0):
    ‖actualScaledDResolvent T d z hz‖≤1/|z.im| :=
  actual_hardy_bounded_diagonal_opNorm T _ _ _ _

theorem actual_scaled_D_weighted_resolvent_symbol (d:ℝ) (hd:0<d) (z:ℂ) (hz:z.im≠0) (n:ℕ):
    ‖(n:ℂ)*actualScaledDResolventSymbol d z n‖≤(1+‖z‖/|z.im|)/d := by
  let q:=actualScaledDResolventSymbol d z n
  have he:(d:ℂ)*((n:ℂ)*q)=1+z*q:=by
    unfold q actualScaledDResolventSymbol
    field_simp [actual_scaled_D_denom_ne d z hz n]
    <;> ring
  have hB:‖(d:ℂ)*((n:ℂ)*q)‖≤1+‖z‖/|z.im|:=by
    rw [he]
    calc
      _≤‖(1:ℂ)‖+‖z*q‖:=norm_add_le _ _
      _=1+‖z‖*‖q‖:=by rw [norm_one,norm_mul]
      _≤_:=by
        rw [div_eq_mul_inv]
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (by simpa only [one_div] using actual_scaled_D_resolvent_symbol_bound d z hz n) (norm_nonneg _)) 1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at hB
  apply (le_div_iff₀ hd).mpr
  simpa only [mul_comm] using hB

theorem actual_scaled_D_resolvent_domain (d:ℝ) (hd:0<d) (z:ℂ) (hz:z.im≠0) (f:H):
    actualScaledDResolvent T d z hz f∈D := by
  change Memℓp (fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (actualScaledDResolvent T d z hz f) n) 2
  have he:(fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (actualScaledDResolvent T d z hz f) n)=
      (fun n:ℕ=>((n:ℂ)*actualScaledDResolventSymbol d z n)*actualHardyCoefficient T f n):=by
    funext n
    rw [actual_scaled_D_resolvent_coeff T,mul_assoc]
  rw [he]
  exact actual_hardy_diagonal_mem T _ _ (by positivity) (actual_scaled_D_weighted_resolvent_symbol d hd z hz) f

theorem actual_scaled_D_resolvent_right (d:ℝ) (hd:0<d) (z:ℂ) (hz:z.im≠0) (f:H):
    (d:ℂ) • actualHardyDerivative T ⟨actualScaledDResolvent T d z hz f,
      actual_scaled_D_resolvent_domain T d hd z hz f⟩-z • actualScaledDResolvent T d z hz f=f := by
  apply actual_hardy_coeff_ext T
  intro n
  simp only [actualHardyCoefficient,inner_sub_right,inner_smul_right]
  change (d:ℂ)*actualHardyCoefficient T (actualHardyDerivative T _) n-
    z*actualHardyCoefficient T (actualScaledDResolvent T d z hz f) n=actualHardyCoefficient T f n
  rw [actual_hardy_derivative_coefficient T,actual_scaled_D_resolvent_coeff T]
  unfold actualScaledDResolventSymbol
  field_simp [actual_scaled_D_denom_ne d z hz n]
  <;> ring

theorem actual_scaled_D_resolvent_left (d:ℝ) (z:ℂ) (hz:z.im≠0) (f:D):
    actualScaledDResolvent T d z hz ((d:ℂ) • actualHardyDerivative T f-z • (f:H))=f := by
  apply actual_hardy_coeff_ext T
  intro n
  rw [actual_scaled_D_resolvent_coeff T]
  simp only [actualHardyCoefficient,inner_sub_right,inner_smul_right]
  change actualScaledDResolventSymbol d z n*((d:ℂ)*actualHardyCoefficient T (actualHardyDerivative T f) n-
    z*actualHardyCoefficient T f n)=actualHardyCoefficient T f n
  rw [actual_hardy_derivative_coefficient T]
  unfold actualScaledDResolventSymbol
  field_simp [actual_scaled_D_denom_ne d z hz n]
  <;> ring

theorem actual_scaled_D_imag_weight_bound (d Y:ℝ) (hd:0<d) (hY:Y≠0) (n:ℕ):
    ‖(n:ℂ)*actualScaledDResolventSymbol d ((Y:ℂ)*I) n‖≤1/d := by
  have hRe:=Complex.abs_re_le_norm ((d:ℂ)*(n:ℂ)-(Y:ℂ)*I)
  have hdn:d*(n:ℝ)≤‖(d:ℂ)*(n:ℂ)-(Y:ℂ)*I‖:=by
    simpa [Complex.mul_re,abs_of_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _))] using hRe
  have hz:(((Y:ℂ)*I):ℂ).im≠0:=by simpa using hY
  unfold actualScaledDResolventSymbol
  rw [←div_eq_mul_inv,norm_div,Complex.norm_natCast]
  exact (div_le_div_iff₀ (norm_pos_iff.mpr (actual_scaled_D_denom_ne d ((Y:ℂ)*I) hz n)) hd).mpr
    (by simpa only [one_mul,mul_one,mul_comm] using hdn)

theorem actual_scaled_D_imag_resolvent_derivative_norm (d Y:ℝ) (hd:0<d) (hY:Y≠0) (f:H):
    let z:ℂ:=(Y:ℂ)*I
    let hz: z.im≠0:=by simpa [z] using hY
    ‖actualHardyDerivative T ⟨actualScaledDResolvent T d z hz f,actual_scaled_D_resolvent_domain T d hd z hz f⟩‖≤
      (1/d)*‖f‖ := by
  intro z hz
  let q (n:ℕ):ℂ:=(n:ℂ)*actualScaledDResolventSymbol d z n
  have hB:∀ n,‖q n‖≤1/d:=actual_scaled_D_imag_weight_bound d Y hd hY
  let A:=actualHardyBoundedDiagonal T q (1/d) (by positivity) hB
  have he:actualHardyDerivative T ⟨actualScaledDResolvent T d z hz f,actual_scaled_D_resolvent_domain T d hd z hz f⟩=A f:=by
    apply actual_hardy_coeff_ext T
    intro n
    rw [actual_hardy_derivative_coefficient T,actual_scaled_D_resolvent_coeff T,
      actual_hardy_bounded_diagonal_coefficient T]
    unfold q
    ring
  rw [he]
  exact (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right (actual_hardy_bounded_diagonal_opNorm T q _ _ hB) (norm_nonneg _))

#print axioms BOActual.actual_scaled_D_denom_bound
#print axioms BOActual.actual_scaled_D_denom_ne
#print axioms BOActual.actual_scaled_D_resolvent_symbol_bound
#print axioms BOActual.actual_scaled_D_resolvent_coeff
#print axioms BOActual.actual_scaled_D_resolvent_opNorm
#print axioms BOActual.actual_scaled_D_weighted_resolvent_symbol
#print axioms BOActual.actual_scaled_D_resolvent_domain
#print axioms BOActual.actual_scaled_D_resolvent_right
#print axioms BOActual.actual_scaled_D_resolvent_left
#print axioms BOActual.actual_scaled_D_imag_weight_bound
#print axioms BOActual.actual_scaled_D_imag_resolvent_derivative_norm
end BOActual
