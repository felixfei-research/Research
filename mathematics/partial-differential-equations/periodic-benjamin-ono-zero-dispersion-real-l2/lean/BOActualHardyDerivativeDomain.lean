import BOActualHardyL2Space

/-! Actual Fourier-diagonal unbounded derivative D=-i∂ on the
nonnegative Hardy subspace. The domain is the genuine square-summable
weighted coefficient condition. The operator is linear, symmetric,
contains the entire Hardy polynomial core and has dense domain. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "H" => actualHardySpace T
local notation "l2" => lp (fun _n:ℕ=>ℂ) 2

theorem actual_hardy_basis_orthonormal : Orthonormal ℂ (actualHardyBasis T):=
  orthonormal_iff_ite.mpr (actual_hardy_basis_inner T)

theorem actual_hardy_basis_span_orthogonal_bot :
    (Submodule.span ℂ (Set.range (actualHardyBasis T)))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  apply actual_hardy_basis_total T
  intro n
  have hn:actualHardyBasis T n∈Submodule.span ℂ (Set.range (actualHardyBasis T)):=Submodule.subset_span ⟨n,rfl⟩
  exact Submodule.inner_right_of_mem_orthogonal hn hx

def actualHardyHilbertBasis : HilbertBasis ℕ ℂ H:=
  HilbertBasis.mkOfOrthogonalEqBot (actual_hardy_basis_orthonormal T) (actual_hardy_basis_span_orthogonal_bot T)

theorem actual_hardy_Hilbert_basis_eq (n:ℕ):actualHardyHilbertBasis T n=actualHardyBasis T n:=by
  unfold actualHardyHilbertBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

def actualHardyCoefficient (f:H) (n:ℕ):ℂ:=inner ℂ (actualHardyBasis T n) f

theorem actual_hardy_repr_coefficient (f:H) (n:ℕ):
    (actualHardyHilbertBasis T).repr f n=actualHardyCoefficient T f n := by
  rw [HilbertBasis.repr_apply_apply,actual_hardy_Hilbert_basis_eq T]
  rfl

def actualHardyDerivativeDomain : Submodule ℂ H where
  carrier:={f | Memℓp (fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T f n) 2}
  zero_mem':=by simp [actualHardyCoefficient,zero_mem_ℓp']
  add_mem':=by
    intro f g hf hg
    have h:=Memℓp.add hf hg
    change Memℓp (fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (f+g) n) 2
    have hfun:(fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (f+g) n)=(fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T f n)+(fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T g n):=by
      funext n; simp [actualHardyCoefficient,inner_add_right,mul_add]
    rw [hfun]
    exact h
  smul_mem':=by
    intro c f hf
    have h:=Memℓp.const_smul hf c
    change Memℓp (fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (c • f) n) 2
    have hfun:(fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T (c • f) n)=c • (fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T f n):=by
      funext n; simp [actualHardyCoefficient,inner_smul_right,smul_eq_mul,mul_left_comm]
    rw [hfun]
    exact h

def actualHardyDerivative :actualHardyDerivativeDomain T→ₗ[ℂ]H where
  toFun f:=(actualHardyHilbertBasis T).repr.symm
    (⟨fun n:ℕ=>(n:ℂ)*actualHardyCoefficient T f n,f.property⟩:l2)
  map_add' f g:=by
    apply (actualHardyHilbertBasis T).repr.injective
    rw [map_add]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext n
    change (n:ℂ)*actualHardyCoefficient T ((f:H)+(g:H)) n=
      (n:ℂ)*actualHardyCoefficient T f n+(n:ℂ)*actualHardyCoefficient T g n
    simp [actualHardyCoefficient,inner_add_right,mul_add]
  map_smul' c f:=by
    apply (actualHardyHilbertBasis T).repr.injective
    rw [map_smul]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext n
    change (n:ℂ)*actualHardyCoefficient T (c • (f:H)) n=
      c*((n:ℂ)*actualHardyCoefficient T f n)
    simp [actualHardyCoefficient,inner_smul_right,mul_left_comm]

theorem actual_hardy_derivative_coefficient (f:actualHardyDerivativeDomain T) (n:ℕ):
    actualHardyCoefficient T (actualHardyDerivative T f) n=(n:ℂ)*actualHardyCoefficient T f n:=by
  rw [←actual_hardy_repr_coefficient T]
  change (actualHardyHilbertBasis T).repr ((actualHardyHilbertBasis T).repr.symm _) n=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem actual_hardy_derivative_symmetry (f g:actualHardyDerivativeDomain T):
    inner ℂ (actualHardyDerivative T f) (g:H)=inner ℂ (f:H) (actualHardyDerivative T g) := by
  rw [←(actualHardyHilbertBasis T).tsum_inner_mul_inner,←(actualHardyHilbertBasis T).tsum_inner_mul_inner]
  apply tsum_congr
  intro n
  rw [actual_hardy_Hilbert_basis_eq T,←inner_conj_symm (actualHardyDerivative T f) (actualHardyBasis T n),
    ←inner_conj_symm (f:H) (actualHardyBasis T n)]
  change conj (actualHardyCoefficient T (actualHardyDerivative T f) n)*actualHardyCoefficient T g n=
    conj (actualHardyCoefficient T f n)*actualHardyCoefficient T (actualHardyDerivative T g) n
  rw [actual_hardy_derivative_coefficient T,actual_hardy_derivative_coefficient T,map_mul,Complex.conj_natCast]
  ring

theorem actual_hardy_basis_in_derivative_domain (n:ℕ):actualHardyBasis T n∈actualHardyDerivativeDomain T := by
  change Memℓp (fun m:ℕ=>(m:ℂ)*actualHardyCoefficient T (actualHardyBasis T n) m) 2
  have h:(fun m:ℕ=>(m:ℂ)*actualHardyCoefficient T (actualHardyBasis T n) m)=
      (fun m=>(lp.single 2 n (n:ℂ):l2) m):=by
    funext m
    unfold actualHardyCoefficient
    rw [actual_hardy_basis_inner T,lp.single_apply]
    by_cases e:m=n
    · subst m; simp
    · simp [e,Ne.symm e]
  rw [h]
  exact (lp.single 2 n (n:ℂ):l2).property

theorem actual_hardy_derivative_basis (n:ℕ):
    actualHardyDerivative T ⟨actualHardyBasis T n,actual_hardy_basis_in_derivative_domain T n⟩=
      (n:ℂ) • actualHardyBasis T n := by
  apply (actualHardyHilbertBasis T).repr.injective
  apply lp.ext
  funext m
  simp only [actual_hardy_repr_coefficient T,actual_hardy_derivative_coefficient T]
  change (m:ℂ)*actualHardyCoefficient T (actualHardyBasis T n) m=
     actualHardyCoefficient T ((n:ℂ) • actualHardyBasis T n) m
  unfold actualHardyCoefficient
  rw [inner_smul_right,actual_hardy_basis_inner T]
  by_cases h:m=n
  · simp [h]
  · simp [h]

theorem actual_hardy_derivative_domain_dense :
    Dense (actualHardyDerivativeDomain T:Set H) := by
  have hSpan:Submodule.span ℂ (Set.range (actualHardyBasis T))≤actualHardyDerivativeDomain T:=
    Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩;exact actual_hardy_basis_in_derivative_domain T n)
  have hCl:(Submodule.span ℂ (Set.range (actualHardyBasis T))).topologicalClosure=⊤:=by
    rw [←Submodule.orthogonal_orthogonal_eq_closure,actual_hardy_basis_span_orthogonal_bot T,Submodule.bot_orthogonal_eq_top]
  intro x
  apply closure_mono (show _⊆_ from hSpan)
  change x∈(Submodule.span ℂ (Set.range (actualHardyBasis T))).topologicalClosure
  rw [hCl]
  exact Submodule.mem_top

#print axioms BOActual.actual_hardy_basis_orthonormal
#print axioms BOActual.actual_hardy_basis_span_orthogonal_bot
#print axioms BOActual.actual_hardy_Hilbert_basis_eq
#print axioms BOActual.actual_hardy_repr_coefficient
#print axioms BOActual.actual_hardy_derivative_coefficient
#print axioms BOActual.actual_hardy_derivative_symmetry
#print axioms BOActual.actual_hardy_basis_in_derivative_domain
#print axioms BOActual.actual_hardy_derivative_basis
#print axioms BOActual.actual_hardy_derivative_domain_dense
end BOActual
