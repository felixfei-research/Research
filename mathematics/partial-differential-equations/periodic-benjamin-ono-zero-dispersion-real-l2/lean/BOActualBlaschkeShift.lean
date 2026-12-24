import BOActualScalarCauchyResolvent

/-! Actual abstract Hardy shift Blaschke multiplier: rational
isometry (S-aI)(I-conj(a)S)⁻¹ constructed by a genuine Banach-algebra
inverse, not postulated. The geometric kernel is exactly its vacuum
eigenvector for the adjoint. -/
set_option maxHeartbeats 2000000
noncomputable section
open ContinuousLinearMap
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_blaschke_num_den_norm (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (x:H):
    ‖S x-conj b • x‖=‖x-b • S x‖ := by
  have hInner: (conj b * inner ℂ (S x) x).re=(b*inner ℂ x (S x)).re:=by
    rw [←inner_conj_symm (S x) x,←map_mul,Complex.conj_re]
  have hSq:‖S x-conj b • x‖^2=‖x-b • S x‖^2:=by
    rw [norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
    simp only [norm_smul,hS,Complex.norm_conj,inner_smul_right]
    rw [show RCLike.re (conj b * inner ℂ (S x) x)=RCLike.re (b*inner ℂ x (S x)) from hInner]
  nlinarith [norm_nonneg (S x-conj b • x),norm_nonneg (x-b • S x)]

def actualBlaschkeDenom (S:H→L[ℂ]H) (b:ℂ):H→L[ℂ]H:=1-b • S
def actualBlaschkeNumer (S:H→L[ℂ]H) (b:ℂ):H→L[ℂ]H:=S-conj b • 1

theorem actual_blaschke_denom_unit (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1):
    IsUnit (actualBlaschkeDenom S b) := by
  have hOp:‖S‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by rw [hS,one_mul])
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  exact ((mul_le_mul_of_nonneg_left hOp (norm_nonneg b)).trans_lt (by simpa using hb))

def actualBlaschkeShift (S:H→L[ℂ]H) (b:ℂ):H→L[ℂ]H:=
  actualBlaschkeNumer S b * Ring.inverse (actualBlaschkeDenom S b)

theorem actual_blaschke_shift_mul_denom (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1):
    actualBlaschkeShift S b * actualBlaschkeDenom S b=actualBlaschkeNumer S b := by
  unfold actualBlaschkeShift
  rw [mul_assoc,Ring.inverse_mul_cancel _ (actual_blaschke_denom_unit S b hS hb),mul_one]

theorem actual_blaschke_shift_isometry (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1):
    ∀ x,‖actualBlaschkeShift S b x‖=‖x‖ := by
  intro x
  let D:=actualBlaschkeDenom S b
  let N:=actualBlaschkeNumer S b
  let y:=Ring.inverse D x
  have hy:D y=x:=by
    have h:=congrArg (fun f:H→L[ℂ]H=>f x) (Ring.mul_inverse_cancel D (actual_blaschke_denom_unit S b hS hb))
    exact h
  calc
    ‖actualBlaschkeShift S b x‖=‖N y‖:=rfl
    _=‖D y‖:=actual_blaschke_num_den_norm S b hS y
    _=‖x‖:=by rw [hy]

theorem actual_hardy_raw_vacuum_coefficient (S:H→L[ℂ]H) (e:H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (he:‖e‖=1) (hOrth:S.adjoint e=0) (hb:‖b‖<1):
    inner ℂ e (actualRawHardyKernel S e b)=1 := by
  conv_lhs=>rw [actual_raw_hardy_kernel_decomp S e b hS he hb]
  rw [inner_add_right,inner_smul_right,←S.adjoint_inner_left,hOrth,inner_zero_left,mul_zero,add_zero,
    inner_self_eq_norm_sq_to_K,he]
  norm_num

theorem actual_hardy_kernel_shift_adjoint_eigen (S:H→L[ℂ]H) (e:H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (hS':∀ x,S.adjoint (S x)=x) (he:‖e‖=1) (hOrth:S.adjoint e=0) (hb:‖b‖<1):
    S.adjoint (actualHardyKernel S e b)=b • actualHardyKernel S e b := by
  conv_lhs=>rw [actual_hardy_kernel_decomp S e b hS he hb]
  rw [map_add,map_smul,map_smul,hOrth,smul_zero,zero_add,hS']

theorem actual_shift_adjoint_eigen_basis_coefficients (S:H→L[ℂ]H) (e y:H) (b:ℂ)
    (hEig:S.adjoint y=b • y) (n:ℕ):
    inner ℂ (actualShiftBasis S e n) y=b^n*inner ℂ e y:=by
  induction n with
  | zero=>simp [actualShiftBasis]
  | succ n hn=>
    rw [actualShiftBasis,←S.adjoint_inner_right,hEig,inner_smul_right,hn,pow_succ']
    ring

theorem actual_shift_adjoint_eigenspace_line (S:H→L[ℂ]H) (e y:H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (hS':∀ x,S.adjoint (S x)=x)
    (he:‖e‖=1) (hOrth:S.adjoint e=0) (hb:‖b‖<1)
    (hTotal:∀ z:H,(∀ n,inner ℂ (actualShiftBasis S e n) z=0)→z=0)
    (hEig:S.adjoint y=b • y):
    y=inner ℂ e y • actualRawHardyKernel S e b := by
  let u:=actualRawHardyKernel S e b
  let c:=inner ℂ e y
  have hu:S.adjoint u=b • u:=by
    change S.adjoint (actualRawHardyKernel S e b)=_
    conv_lhs=>rw [actual_raw_hardy_kernel_decomp S e b hS he hb]
    rw [map_add,map_smul,hOrth,zero_add,hS']
  have heU:inner ℂ e u=1:=actual_hardy_raw_vacuum_coefficient S e b hS he hOrth hb
  apply sub_eq_zero.mp
  apply hTotal
  intro n
  rw [inner_sub_right,inner_smul_right,actual_shift_adjoint_eigen_basis_coefficients S e y b hEig n,
    actual_shift_adjoint_eigen_basis_coefficients S e u b hu n,heU,mul_one]
  ring

#print axioms BOActual.actual_blaschke_num_den_norm
#print axioms BOActual.actual_blaschke_denom_unit
#print axioms BOActual.actual_blaschke_shift_mul_denom
#print axioms BOActual.actual_blaschke_shift_isometry
#print axioms BOActual.actual_hardy_raw_vacuum_coefficient
#print axioms BOActual.actual_hardy_kernel_shift_adjoint_eigen
#print axioms BOActual.actual_shift_adjoint_eigen_basis_coefficients
#print axioms BOActual.actual_shift_adjoint_eigenspace_line
end BOActual
