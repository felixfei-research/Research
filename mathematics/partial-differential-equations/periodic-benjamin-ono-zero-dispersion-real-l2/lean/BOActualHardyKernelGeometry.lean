import BOActualResolventWeakCompression
import Mathlib.Analysis.SpecificLimits.Normed

/-! Actual geometric Hardy reproducing vectors for an isometric
unilateral shift with vacuum perpendicular to its range. The kernel
is an absolutely summable vector series, and its exact normalization
and one-step decomposition follow from the actual Hilbert geometry. -/
set_option maxHeartbeats 1800000
noncomputable section
open ContinuousLinearMap Filter Topology
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualShiftBasis (B:H→L[ℂ]H) (e:H):ℕ→H
  | 0=>e
  | n+1=>B (actualShiftBasis B e n)

theorem actual_shift_basis_norm (B:H→L[ℂ]H) (e:H) (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1)
    (n:ℕ):‖actualShiftBasis B e n‖=1:=by
  induction n with
  | zero=>exact he
  | succ n hn=>simpa only [actualShiftBasis,hB] using hn

theorem actual_shift_series_summable (B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hb:‖b‖<1):
    Summable (fun n=>b^n • actualShiftBasis B e n) := by
  apply Summable.of_norm
  simpa only [norm_smul,norm_pow,actual_shift_basis_norm B e hB he,mul_one] using
    (summable_geometric_of_lt_one (norm_nonneg b) hb)

def actualRawHardyKernel (B:H→L[ℂ]H) (e:H) (b:ℂ):H:=
  ∑' n,b^n • actualShiftBasis B e n

theorem actual_raw_hardy_kernel_decomp (B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hb:‖b‖<1):
    actualRawHardyKernel B e b=e+b • B (actualRawHardyKernel B e b) := by
  let f (n:ℕ):=b^n • actualShiftBasis B e n
  have hS:Summable f:=actual_shift_series_summable B e b hB he hb
  change (∑' n,f n)=e+b • B (∑' n,f n)
  conv_lhs=>rw [hS.tsum_eq_zero_add]
  have h0:f 0=e:=by simp [f,actualShiftBasis]
  rw [h0]
  congr 1
  let L:H→L[ℂ]H:=b • B
  change (∑' n,f (n+1))=L (∑' n,f n)
  rw [L.map_tsum hS]
  congr 1
  funext n
  simp only [L,ContinuousLinearMap.smul_apply,f,actualShiftBasis,pow_succ',map_smul,smul_smul]
  rw [mul_comm b]


def actualHardyNormalization (b:ℂ):ℝ:=Real.sqrt (1-‖b‖^2)

def actualHardyKernel (B:H→L[ℂ]H) (e:H) (b:ℂ):H:=
  (actualHardyNormalization b:ℂ) • actualRawHardyKernel B e b

theorem actual_hardy_normalization_pos (b:ℂ) (hb:‖b‖<1):
    0<actualHardyNormalization b:=by
  unfold actualHardyNormalization
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg b]

theorem actual_hardy_kernel_decomp (B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hb:‖b‖<1):
    actualHardyKernel B e b=(actualHardyNormalization b:ℂ) • e+b • B (actualHardyKernel B e b) := by
  unfold actualHardyKernel
  conv_lhs=>rw [actual_raw_hardy_kernel_decomp B e b hB he hb]
  simp only [smul_add,map_smul,smul_smul]
  rw [mul_comm b]

theorem actual_hardy_kernel_norm (B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hOrth:B.adjoint e=0) (hb:‖b‖<1):
    ‖actualHardyKernel B e b‖=1 := by
  let v:=actualHardyKernel B e b
  let c:=actualHardyNormalization b
  have hc:0<c:=actual_hardy_normalization_pos b hb
  have hc2:c^2=1-‖b‖^2:=Real.sq_sqrt (by nlinarith [norm_nonneg b])
  have hV:v=(c:ℂ) • e+b • B v:=actual_hardy_kernel_decomp B e b hB he hb
  have hInner:inner ℂ ((c:ℂ) • e) (b • B v)=0:=by
    rw [inner_smul_left,inner_smul_right,←B.adjoint_inner_left,hOrth,inner_zero_left,mul_zero,mul_zero]
  have hSq:‖v‖^2=c^2+‖b‖^2*‖v‖^2:=by
    conv_lhs=>rw [hV]
    rw [pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hInner]
    simp only [norm_smul,hB,he,mul_one,Complex.norm_real,Real.norm_of_nonneg hc.le,pow_two]
    ring
  have hN:‖v‖^2=1:=by
    have hp:0<1-‖b‖^2:=by nlinarith [norm_nonneg b]
    have hz:(1-‖b‖^2)*(‖v‖^2-1)=0:=by rw [hc2] at hSq;linarith only [hSq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')
  nlinarith [norm_nonneg v]

#print axioms BOActual.actual_shift_basis_norm
#print axioms BOActual.actual_shift_series_summable
#print axioms BOActual.actual_raw_hardy_kernel_decomp
#print axioms BOActual.actual_hardy_normalization_pos
#print axioms BOActual.actual_hardy_kernel_decomp
#print axioms BOActual.actual_hardy_kernel_norm
end BOActual
