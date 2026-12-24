import BOActualPhysicalSchurPerturbation

/-! Assemble both actual physical regulator cases without identifying
their domains. Each carries a genuine selected resolvent, its actual
lower resolvent, the common derivative-core action and Eq. (5). -/
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 600000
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

structure ActualPhysicalSchurData (a:ℂ) (ha:‖a‖<1) (d:ℝ) (φ:L) (z:ℂ) where
  domain : Submodule ℂ H
  A : domain→ₗ[ℂ]H
  symmetry : ∀ f g:domain,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g)
  coreIncl : D≤domain
  coreAction : ∀ f:D,A ⟨(f:H),coreIncl f.property⟩=actualHardyPositiveRegulator T d φ f
  R : ActualDomainResolvent domain A z
  Q : H→L[ℂ]H
  schur : ∀ f:H,
    let B:=actualHardyCircleBlaschke T a
    let k:=actualPhysicalHardyKernel T a
    B.adjoint (R.op (B f))=Q f+(actualPair (R.op k) k)⁻¹ •
      actualRankOne (B.adjoint (R.op k)) (B.adjoint (R.op.adjoint k)) f
  perturbation : ‖Q-R.op‖≤d*‖actualHardyPoissonContinuous T a ha‖/|z.im|^2

def actualPositivePhysicalSchurData (a:ℂ) (ha:‖a‖<1) (d:ℝ) (hd:0<d) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0):ActualPhysicalSchurData T a ha d φ z where
  domain:=D
  A:=actualHardyPositiveRegulator T d φ
  symmetry:=actual_Hardy_positive_regulator_symmetric T d φ hφ
  coreIncl:=le_rfl
  coreAction:=fun _=>rfl
  R:=actualPositiveRegulatorResolvent T d hd φ hφ z hz
  Q:=(actualPositiveRegulatorResolvent T d hd (φ+(d:ℂ) • actualHardyPoissonSymbol T a ha)
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz).op
  schur:=actual_positive_regulator_physical_schur T a ha d hd φ hφ z hz
  perturbation:=actual_positive_physical_schur_perturbation T a ha d hd φ hφ z hz

def actualZeroPhysicalSchurData (a:ℂ) (ha:‖a‖<1) (φ:L) (M:ℝ) (hM:0≤M)
    (hB:∀ᵐ x∂μ,‖φ x‖≤M) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0):
    ActualPhysicalSchurData T a ha 0 φ z where
  domain:=⊤
  A:=actualFullDomainOperator (actualBoundedHardyToeplitz T φ M hM hB)
  symmetry:=fun f g=>actual_bounded_Toeplitz_real_symmetry T φ M hM hB hφ f g
  coreIncl:=le_top
  coreAction:=by
    intro f
    change actualBoundedHardyToeplitz T φ M hM hB f=actualHardyPositiveRegulator T 0 φ f
    rw [actual_bounded_Toeplitz_agrees_domain T]
    simp [actualHardyPositiveRegulator]
  R:=actualZeroRegulatorResolvent T φ M hM hB hφ z hz
  Q:=(actualZeroRegulatorResolvent T φ M hM hB hφ z hz).op
  schur:=actual_zero_regulator_physical_schur T a ha φ M hM hB hφ z hz
  perturbation:=by
    rw [zero_mul,zero_div]
    apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
    intro f
    change ‖(actualZeroRegulatorResolvent T φ M hM hB hφ z hz).op f-
      (actualZeroRegulatorResolvent T φ M hM hB hφ z hz).op f‖≤0*‖f‖
    simp

theorem actual_physical_schur_data_exists (a:ℂ) (ha:‖a‖<1) (d:ℝ) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (hCase:0<d ∨ (d=0 ∧ ∃ M≥0,∀ᵐ x∂μ,‖φ x‖≤M))
    (z:ℂ) (hz:z.im≠0):Nonempty (ActualPhysicalSchurData T a ha d φ z) := by
  rcases hCase with hd|⟨rfl,M,hM,hB⟩
  · exact ⟨actualPositivePhysicalSchurData T a ha d hd φ hφ z hz⟩
  · exact ⟨actualZeroPhysicalSchurData T a ha φ M hM hB hφ z hz⟩

def actualPhysicalSchurData (a:ℂ) (ha:‖a‖<1) (d:ℝ) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (hCase:0<d ∨ (d=0 ∧ ∃ M≥0,∀ᵐ x∂μ,‖φ x‖≤M))
    (z:ℂ) (hz:z.im≠0):ActualPhysicalSchurData T a ha d φ z :=
  if hd:0<d then actualPositivePhysicalSchurData T a ha d hd φ hφ z hz
  else by
    have h0:d=0:=(hCase.resolve_left hd).1
    have hB:= (hCase.resolve_left hd).2
    let M:=Classical.choose hB
    have hM:0≤M:=(Classical.choose_spec hB).1
    have hBound:∀ᵐ x∂μ,‖φ x‖≤M:=(Classical.choose_spec hB).2
    subst d
    exact actualZeroPhysicalSchurData T a ha φ M hM hBound hφ z hz

theorem actual_selected_positive_physical_domain (a:ℂ) (ha:‖a‖<1) (d:ℝ) (hd:0<d) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (hCase:0<d ∨ (d=0 ∧ ∃ M≥0,∀ᵐ x∂μ,‖φ x‖≤M))
    (z:ℂ) (hz:z.im≠0):
    (actualPhysicalSchurData T a ha d φ hφ hCase z hz).domain=D := by
  simp [actualPhysicalSchurData,hd,actualPositivePhysicalSchurData]

theorem actual_selected_zero_physical_domain (a:ℂ) (ha:‖a‖<1) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (hCase:0<(0:ℝ) ∨ ((0:ℝ)=0 ∧ ∃ M≥0,∀ᵐ x∂μ,‖φ x‖≤M))
    (z:ℂ) (hz:z.im≠0):
    (actualPhysicalSchurData T a ha 0 φ hφ hCase z hz).domain=⊤ := by
  simp [actualPhysicalSchurData,actualZeroPhysicalSchurData]

#print axioms BOActual.actualPositivePhysicalSchurData
#print axioms BOActual.actualZeroPhysicalSchurData
#print axioms BOActual.actual_physical_schur_data_exists
#print axioms BOActual.actualPhysicalSchurData
#print axioms BOActual.actual_selected_positive_physical_domain
#print axioms BOActual.actual_selected_zero_physical_domain
end BOActual
