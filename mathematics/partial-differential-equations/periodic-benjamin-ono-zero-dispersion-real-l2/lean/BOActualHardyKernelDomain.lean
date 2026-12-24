import BOActualHardyPoissonCompression

/-! The genuine normalized kernel lies in the common derivative
domain, has its stated rational boundary representative, and yields
the exact domain decomposition required for Schur inversion. -/
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local notation "S" => actualHardyShift T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualPhysicalHardyKernel (a:ℂ):H:=actualHardyKernel S (actualHardyBasis T 0) (conj a)

theorem actual_hardy_shift_basis_eq (n:ℕ):actualShiftBasis S (actualHardyBasis T 0) n=actualHardyBasis T n := by
  induction n with
  | zero=>rfl
  | succ n hn=>rw [actualShiftBasis,hn,actual_hardy_shift_basis T]

theorem actual_physical_kernel_norm (a:ℂ) (ha:‖a‖<1):‖actualPhysicalHardyKernel T a‖=1 :=
  actual_hardy_kernel_norm S (actualHardyBasis T 0) (conj a) (actual_hardy_shift_isometry T)
    (actual_hardy_basis_norm T 0) (actual_hardy_shift_vacuum T) (by simpa using ha)

theorem actual_physical_kernel_inverse_denom (a:ℂ) (ha:‖a‖<1):
    actualPhysicalHardyKernel T a=(actualHardyNormalization (conj a):ℂ) •
      actualHardyInverseDenom T (conj a) (actualHardyBasis T 0) := by
  let b:=conj a
  let e:=actualHardyBasis T 0
  let g:=actualRawHardyKernel S e b
  have hb:‖b‖<1:=by simpa [b] using ha
  have hG:g=e+b • S g:=actual_raw_hardy_kernel_decomp S e b (actual_hardy_shift_isometry T)
    (actual_hardy_basis_norm T 0) hb
  have hEq:actualBlaschkeDenom S b g=e:=by
    change g-b • S g=e
    exact sub_eq_of_eq_add hG
  have hI:=congrArg (actualHardyInverseDenom T b) hEq
  have hUnit:=actual_blaschke_denom_unit S b (actual_hardy_shift_isometry T) hb
  have hInv:actualHardyInverseDenom T b (actualBlaschkeDenom S b g)=g:=
    congrArg (fun A:H→L[ℂ]H=>A g) (Ring.inverse_mul_cancel _ hUnit)
  rw [hInv] at hI
  change (actualHardyNormalization b:ℂ) • g=_
  rw [hI]

def actualPhysicalHardyKernelDomain (a:ℂ) (ha:‖a‖<1):D:=
  ⟨actualPhysicalHardyKernel T a,by
    rw [actual_physical_kernel_inverse_denom T a ha]
    obtain ⟨h,_⟩:=actual_hardy_inverse_denom_graph T (conj a) (by simpa using ha)
      ⟨actualHardyBasis T 0,actual_hardy_basis_in_derivative_domain T 0⟩
    exact (actualHardyDerivativeDomain T).smul_mem _ h⟩

theorem actual_physical_kernel_boundary_ae (a:ℂ) (ha:‖a‖<1):
    (actualPhysicalHardyKernel T a:L)=ᵐ[μ]
      (fun x=>(actualHardyNormalization (conj a):ℂ)/(1-conj a*fourier 1 x)) := by
  let b:=conj a
  let e:=actualHardyBasis T 0
  let g:=actualHardyInverseDenom T b e
  let c:ℂ:=actualHardyNormalization b
  have hEq:(actualPhysicalHardyKernel T a:L)=c • (g:L):=
    congrArg Subtype.val (actual_physical_kernel_inverse_denom T a ha)
  have hG:=actual_hardy_inverse_denom_ae T b (by simpa [b] using ha) e
  have he:(e:L)=ᵐ[μ](fun _=>1):=by
    change (@fourierLp T _ 2 _ (0:ℤ):L)=ᵐ[μ] (fun _=>1)
    filter_upwards [@coeFn_fourierLp T _ 2 _ (0:ℤ)] with x hx
    rw [hx,fourier_zero]
  filter_upwards [hG,he,Lp.coeFn_smul c (g:L)] with x hg he' hsm
  rw [hEq,hsm]
  simp only [Pi.smul_apply,smul_eq_mul]
  change c*(g:L) x=c/(1-b*fourier 1 x)
  change (g:L) x=(e:L) x/(1-b*fourier 1 x) at hg
  rw [hg,he']
  ring

theorem actual_physical_kernel_B_adjoint_zero (a:ℂ) (ha:‖a‖<1):
    (actualHardyCircleBlaschke T a).adjoint (actualPhysicalHardyKernel T a)=0 :=
  actual_blaschke_kernel_orthogonal S (actualHardyBasis T 0) (conj a) (actual_hardy_shift_isometry T)
    (actual_hardy_shift_adjoint_left_inverse T) (actual_hardy_basis_norm T 0) (actual_hardy_shift_vacuum T)
    (by simpa using ha)

theorem actual_physical_kernel_decomposition (a:ℂ) (ha:‖a‖<1) (f:H):
    f=actualPair f (actualPhysicalHardyKernel T a) • actualPhysicalHardyKernel T a+
      actualHardyCircleBlaschke T a ((actualHardyCircleBlaschke T a).adjoint f) :=
  actual_blaschke_codim_one_decomposition S (actualHardyBasis T 0) (conj a)
    (actual_hardy_shift_isometry T) (actual_hardy_shift_adjoint_left_inverse T)
    (actual_hardy_basis_norm T 0) (actual_hardy_shift_vacuum T) (by simpa using ha)
    (fun z hz=>actual_hardy_basis_total T z (by intro n;rw [←actual_hardy_shift_basis_eq T n];exact hz n)) f

theorem actual_physical_kernel_domain_decomposition (a:ℂ) (ha:‖a‖<1) (f:D):
    ∃ g:D,(g:H)=(actualHardyCircleBlaschke T a).adjoint f ∧
      (f:H)=actualPair (f:H) (actualPhysicalHardyKernel T a) • actualPhysicalHardyKernel T a+
        actualHardyCircleBlaschke T a g := by
  obtain ⟨hg,_⟩:=actual_hardy_blaschke_adjoint_graph T a ha f
  exact ⟨⟨_,hg⟩,rfl,actual_physical_kernel_decomposition T a ha f⟩

#print axioms BOActual.actual_hardy_shift_basis_eq
#print axioms BOActual.actual_physical_kernel_norm
#print axioms BOActual.actual_physical_kernel_inverse_denom
#print axioms BOActual.actualPhysicalHardyKernelDomain
#print axioms BOActual.actual_physical_kernel_boundary_ae
#print axioms BOActual.actual_physical_kernel_B_adjoint_zero
#print axioms BOActual.actual_physical_kernel_decomposition
#print axioms BOActual.actual_physical_kernel_domain_decomposition
end BOActual
