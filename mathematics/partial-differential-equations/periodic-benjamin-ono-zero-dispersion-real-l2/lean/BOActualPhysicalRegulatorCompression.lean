import BOActualHardyKernelDomain
import BOActualVariableDomainMoment

/-! Actual physical lower diagonal blocks, with their resolvents.
The compressed positive regulator is the same physical regulator
with symbol φ+d P_a, and the zero-regulator bounded Toeplitz remains
unchanged. No compressed left inverse is assumed separately. -/
set_option maxHeartbeats 5500000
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
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_hardy_toeplitz_symbol_add (φ ψ:L) (f:D):
    actualHardyToeplitz T (φ+ψ) f=actualHardyToeplitz T φ f+actualHardyToeplitz T ψ f := by
  change (actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T (φ+ψ) f)=_
  unfold actualHardyToeplitzProduct
  change _=(actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f)+
    (actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T ψ f)
  simp only [actualHardyToeplitzProduct,map_add]

theorem actual_hardy_toeplitz_symbol_smul (α:ℂ) (φ:L) (f:D):
    actualHardyToeplitz T (α • φ) f=α • actualHardyToeplitz T φ f := by
  change (actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T (α • φ) f)=
    α • (actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f)
  simp only [actualHardyToeplitzProduct,map_smul]

def actualHardyToeplitzSymbolMap (f:D):L→L[ℂ]H:=
  (actualHardySpace T).orthogonalProjection.comp
    (actualBoundedCoreMultiplier μ (actualHardyDomainContinuous T f)
      (actualHardyDomainContinuous T f).continuous.measurable.aestronglyMeasurable
      ‖actualHardyDomainContinuous T f‖ (norm_nonneg _) (ae_of_all _ fun x=>ContinuousMap.norm_coe_le_norm _ x))

theorem actual_hardy_regulator_core_convergence {ι:Type*} (l:Filter ι) (d:ι→ℝ) (φ:ι→L) (ψ:L)
    (hd:Tendsto d l (𝓝 0)) (hφ:Tendsto φ l (𝓝 ψ)) (f:D):
    Tendsto (fun j=>actualHardyPositiveRegulator T (d j) (φ j) f) l
      (𝓝 (actualHardyToeplitz T ψ f)) := by
  have hA:Tendsto (fun j=>(d j:ℂ) • actualHardyDerivative T f) l (𝓝 (0:H)):=by
    have hdc:= (Complex.continuous_ofReal.tendsto 0).comp hd
    simpa only [Complex.ofReal_zero,zero_smul] using hdc.smul (tendsto_const_nhds (x:=actualHardyDerivative T f))
  have hB:Tendsto (fun j=>actualHardyToeplitz T (φ j) f) l (𝓝 (actualHardyToeplitz T ψ f)):=
    ((actualHardyToeplitzSymbolMap T f).continuous.tendsto ψ).comp hφ
  simpa only [actualHardyPositiveRegulator,LinearMap.add_apply,LinearMap.smul_apply,zero_add] using hA.add hB

def actualHardyBlaschkeOnDomain (a:ℂ) (ha:‖a‖<1):D→ₗ[ℂ]D:=
  (((actualHardyCircleBlaschke T a).toLinearMap).comp (actualHardyDerivativeDomain T).subtype).codRestrict D
    (fun f=>(actual_hardy_circle_blaschke_comm_graph T a ha f).choose)

theorem actual_hardy_positive_regulator_lower_block (a:ℂ) (ha:‖a‖<1) (d:ℝ) (φ:L) (f:D):
    (actualHardyCircleBlaschke T a).adjoint (actualHardyPositiveRegulator T d φ (actualHardyBlaschkeOnDomain T a ha f))=
      actualHardyPositiveRegulator T d (φ+(d:ℂ) • actualHardyPoissonSymbol T a ha) f := by
  obtain ⟨hB,hEq⟩:=actual_hardy_blaschke_derivative_compression T a ha f
  have hBD:(actualHardyBlaschkeOnDomain T a ha f:D)=⟨actualHardyCircleBlaschke T a f,hB⟩:=rfl
  rw [hBD]
  simp only [actualHardyPositiveRegulator,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  rw [hEq,actual_hardy_blaschke_toeplitz_compression T a ha φ f hB,actual_hardy_toeplitz_symbol_add T,
    actual_hardy_toeplitz_symbol_smul T,smul_add]
  abel

theorem actual_hardy_poisson_real (a:ℂ) (ha:‖a‖<1):
    ∀ᵐ x∂μ,conj (actualHardyPoissonSymbol T a ha x)=actualHardyPoissonSymbol T a ha x := by
  filter_upwards [actual_hardy_poisson_symbol_ae T a ha] with x hx
  rw [hx,Complex.conj_ofReal]

theorem actual_hardy_regulator_compressed_symbol_real (a:ℂ) (ha:‖a‖<1) (d:ℝ) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x):
    ∀ᵐ x∂μ,conj ((φ+(d:ℂ) • actualHardyPoissonSymbol T a ha) x)=
      (φ+(d:ℂ) • actualHardyPoissonSymbol T a ha) x := by
  let ψ:=actualHardyPoissonSymbol T a ha
  filter_upwards [hφ,actual_hardy_poisson_real T a ha,Lp.coeFn_add φ ((d:ℂ) • ψ),Lp.coeFn_smul (d:ℂ) ψ]
    with x h1 h2 h3 h4
  rw [h3]
  simp only [Pi.add_apply]
  rw [h4]
  change conj (ψ x)=ψ x at h2
  simp only [Pi.smul_apply,smul_eq_mul,map_add,map_mul,Complex.conj_ofReal,h1,h2]

theorem actual_hardy_zero_bounded_compression (a:ℂ) (ha:‖a‖<1) (φ:L) (M:ℝ) (hM:0≤M)
    (hφB:∀ᵐ x∂μ,‖φ x‖≤M) (f:H):
    (actualHardyCircleBlaschke T a).adjoint
      (actualBoundedHardyToeplitz T φ M hM hφB (actualHardyCircleBlaschke T a f))=
        actualBoundedHardyToeplitz T φ M hM hφB f := by
  let B:=actualHardyCircleBlaschke T a
  let A:=actualBoundedHardyToeplitz T φ M hM hφB
  have hDense:Dense (D:Set H):=actual_hardy_derivative_domain_dense T
  have hClosed:IsClosed {f:H | B.adjoint (A (B f))=A f}:=
    isClosed_eq ((B.adjoint.continuous.comp A.continuous).comp B.continuous) A.continuous
  have hCore:(D:Set H)⊆{f:H | B.adjoint (A (B f))=A f}:=by
    intro f hf
    obtain ⟨hB,_⟩:=actual_hardy_circle_blaschke_comm_graph T a ha (⟨f,hf⟩:D)
    let g:D:=⟨f,hf⟩
    let Bg:D:=⟨B f,hB⟩
    change B.adjoint (A (Bg:H))=A (g:H)
    rw [actual_bounded_Toeplitz_agrees_domain T,actual_bounded_Toeplitz_agrees_domain T]
    exact actual_hardy_blaschke_toeplitz_compression T a ha φ g hB
  exact (closure_minimal hCore hClosed) (hDense f)

#print axioms BOActual.actual_hardy_toeplitz_symbol_add
#print axioms BOActual.actual_hardy_toeplitz_symbol_smul
#print axioms BOActual.actual_hardy_regulator_core_convergence
#print axioms BOActual.actualHardyBlaschkeOnDomain
#print axioms BOActual.actual_hardy_positive_regulator_lower_block
#print axioms BOActual.actual_hardy_poisson_real
#print axioms BOActual.actual_hardy_regulator_compressed_symbol_real
#print axioms BOActual.actual_hardy_zero_bounded_compression
end BOActual
