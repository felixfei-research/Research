import BOActualPhysicalRegulatorCompression

/-! Literal physical Schur identity (5) in both operator domains.
The lower inverse is the actual constructed regulator inverse,
not an external inverse assumption. The denominator is nonzero
by the genuine imaginary-part resolvent identity. -/
set_option maxHeartbeats 6500000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem actual_domain_resolvent_diagonal_ne_zero (D:Submodule ℂ K) (A:D→ₗ[ℂ]K)
    (hSym:∀ f g:D,inner ℂ (A f) (g:K)=inner ℂ (f:K) (A g)) (z:ℂ) (hz:z.im≠0)
    (R:ActualDomainResolvent D A z) (k:K) (hk:k≠0):
    actualPair (R.op k) k≠0 := by
  intro hm
  have h:=actual_domain_resolvent_diagonal_im D A hSym z R k
  rw [hm,Complex.zero_im] at h
  have hn:‖R.op k‖^2=0:=(mul_eq_zero.mp h.symm).resolve_left hz
  have h0:R.op k=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg (R.op k)])
  have he:=R.right k
  have hSub:(⟨R.op k,R.dom k⟩:D)=0:=Subtype.ext h0
  rw [hSub,h0,map_zero,smul_zero,sub_zero] at he
  exact hk he.symm

variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_physical_kernel_ne_zero (a:ℂ) (ha:‖a‖<1):actualPhysicalHardyKernel T a≠0 := by
  intro e
  have h:=actual_physical_kernel_norm T a ha
  rw [e,norm_zero] at h
  exact zero_ne_one h

theorem actual_physical_kernel_poisson_ae (a:ℂ) (ha:‖a‖<1):
    (fun x=>(‖(actualPhysicalHardyKernel T a:L) x‖^2:ℂ))=ᵐ[μ] actualHardyPoissonSymbol T a ha := by
  filter_upwards [actual_physical_kernel_boundary_ae T a ha,actual_hardy_poisson_symbol_ae T a ha] with x hK hP
  rw [hK,hP,norm_div,Complex.norm_real,Real.norm_of_nonneg (actual_hardy_normalization_pos (conj a) (by simpa using ha)).le,
    ←Complex.ofReal_pow,div_pow]
  unfold actualHardyNormalization actualPoissonBoundary
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg (conj a),show ‖conj a‖<1 by simpa using ha]),Complex.norm_conj]

theorem actual_positive_regulator_physical_schur (a:ℂ) (ha:‖a‖<1) (d:ℝ) (hd:0<d) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0) (f:H):
    let B:=actualHardyCircleBlaschke T a
    let k:=actualPhysicalHardyKernel T a
    let R:=(actualPositiveRegulatorResolvent T d hd φ hφ z hz).op
    let ψ:=φ+(d:ℂ) • actualHardyPoissonSymbol T a ha
    let Q:=(actualPositiveRegulatorResolvent T d hd ψ
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz).op
    B.adjoint (R (B f))=Q f+(actualPair (R k) k)⁻¹ •
      actualRankOne (B.adjoint (R k)) (B.adjoint (R.adjoint k)) f := by
  intro B k R ψ Q
  let A:=actualHardyPositiveRegulator T d φ
  let C:=actualHardyPositiveRegulator T d ψ
  let R0:=actualPositiveRegulatorResolvent T d hd φ hφ z hz
  let Q0:=actualPositiveRegulatorResolvent T d hd ψ
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz
  let kD:=actualPhysicalHardyKernelDomain T a ha
  let BD:=actualHardyBlaschkeOnDomain T a ha
  have hLeft:∀ y:D,Q (B.adjoint (A (BD y))-z • (y:H))=y:=by
    intro y
    rw [actual_hardy_positive_regulator_lower_block T a ha d φ y]
    exact Q0.left y
  have hm:actualPair (R k) k≠0:=actual_domain_resolvent_diagonal_ne_zero D A
    (actual_Hardy_positive_regulator_symmetric T d φ hφ) z hz R0 k
    (actual_physical_kernel_ne_zero T a ha)
  exact actual_compressed_resolvent_schur D A z kD B BD (fun _=>rfl)
    (actual_physical_kernel_B_adjoint_zero T a ha) (actual_physical_kernel_domain_decomposition T a ha)
    R Q R0.dom R0.right hLeft (actual_hardy_circle_blaschke_adjoint_left_inverse T a ha) hm f

def actualZeroRegulatorResolvent (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0):
    ActualDomainResolvent ⊤ (actualFullDomainOperator (actualBoundedHardyToeplitz T φ M hM hB)) z:=
  Classical.choice (actual_zero_regulator_every_nonreal_resolvent T φ M hM hB hφ z hz)

theorem actual_zero_regulator_physical_schur (a:ℂ) (ha:‖a‖<1) (φ:L) (M:ℝ) (hM:0≤M)
    (hB:∀ᵐ x∂μ,‖φ x‖≤M) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0) (f:H):
    let B:=actualHardyCircleBlaschke T a
    let k:=actualPhysicalHardyKernel T a
    let R:=(actualZeroRegulatorResolvent T φ M hM hB hφ z hz).op
    B.adjoint (R (B f))=R f+(actualPair (R k) k)⁻¹ •
      actualRankOne (B.adjoint (R k)) (B.adjoint (R.adjoint k)) f := by
  intro B k R
  let A0:=actualBoundedHardyToeplitz T φ M hM hB
  let A:=actualFullDomainOperator A0
  let R0:=actualZeroRegulatorResolvent T φ M hM hB hφ z hz
  let DD:Submodule ℂ H:=⊤
  let kD:DD:=⟨k,Submodule.mem_top⟩
  let BD:DD→ₗ[ℂ]DD:=(B.toLinearMap.comp DD.subtype).codRestrict DD (fun _=>Submodule.mem_top)
  have hDec:∀ y:DD,∃ yD:DD,(yD:H)=B.adjoint y ∧
      (y:H)=actualPair y kD • (kD:H)+B yD:=by
    intro y
    exact ⟨⟨B.adjoint y,Submodule.mem_top⟩,rfl,actual_physical_kernel_decomposition T a ha y⟩
  have hSym:∀ f g:DD,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g):=
    fun f g=>actual_bounded_Toeplitz_real_symmetry T φ M hM hB hφ f g
  have hLeft:∀ y:DD,R (B.adjoint (A (BD y))-z • (y:H))=y:=by
    intro y
    change R (B.adjoint (A0 (B y))-z • (y:H))=y
    rw [actual_hardy_zero_bounded_compression T a ha φ M hM hB y]
    exact R0.left y
  have hm:actualPair (R k) k≠0:=actual_domain_resolvent_diagonal_ne_zero DD A hSym z hz R0 k
    (actual_physical_kernel_ne_zero T a ha)
  exact actual_compressed_resolvent_schur DD A z kD B BD (fun _=>rfl)
    (actual_physical_kernel_B_adjoint_zero T a ha) hDec R R R0.dom R0.right hLeft
    (actual_hardy_circle_blaschke_adjoint_left_inverse T a ha) hm f

#print axioms BOActual.actual_domain_resolvent_diagonal_ne_zero
#print axioms BOActual.actual_physical_kernel_ne_zero
#print axioms BOActual.actual_physical_kernel_poisson_ae
#print axioms BOActual.actual_positive_regulator_physical_schur
#print axioms BOActual.actualZeroRegulatorResolvent
#print axioms BOActual.actual_zero_regulator_physical_schur
end BOActual
