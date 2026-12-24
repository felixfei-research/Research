import BOActualPhysicalSchurResolvent

/-! The lower resolvent in the actual physical Schur formula is an
operator-norm perturbation of size d · sup P_a / |Im z|². This is
the genuine second inverse identity on the actual derivative domain. -/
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

theorem actual_hardy_bounded_toeplitz_opNorm (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M):
    ‖actualBoundedHardyToeplitz T φ M hM hB‖≤M := by
  let P: L→L[ℂ]H:=(actualHardySpace T).orthogonalProjection
  let J:H→L[ℂ]L:=(actualHardySpace T).subtypeL
  let Mφ:L→L[ℂ]L:=actualBoundedCoreMultiplier μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB
  have hP:‖P‖≤1:=Submodule.orthogonalProjection_norm_le _
  have hJ:‖J‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro f;change ‖(f:L)‖≤1*‖f‖;simp)
  have hMφ:‖Mφ‖≤M:=actual_core_multiplier_opNorm μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  change ‖P (Mφ (J f))‖≤M*‖f‖
  calc
    _≤‖P‖*‖Mφ (J f)‖:=P.le_opNorm _
    _≤1*‖Mφ (J f)‖:=mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _=‖Mφ (J f)‖:=one_mul _
    _≤‖Mφ‖*‖J f‖:=Mφ.le_opNorm _
    _≤M*‖J f‖:=mul_le_mul_of_nonneg_right hMφ (norm_nonneg _)
    _=M*‖f‖:=rfl

theorem actual_positive_physical_schur_perturbation (a:ℂ) (ha:‖a‖<1) (d:ℝ) (hd:0<d) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0):
    let R:=(actualPositiveRegulatorResolvent T d hd φ hφ z hz).op
    let ψ:=φ+(d:ℂ) • actualHardyPoissonSymbol T a ha
    let Q:=(actualPositiveRegulatorResolvent T d hd ψ
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz).op
    ‖Q-R‖≤d*‖actualHardyPoissonContinuous T a ha‖/|z.im|^2 := by
  intro R ψ Q
  let P:=actualHardyPoissonSymbol T a ha
  let M:=‖actualHardyPoissonContinuous T a ha‖
  let hPb:=actual_hardy_poisson_symbol_bounded T a ha
  let K:=actualBoundedHardyToeplitz T P M (norm_nonneg _) hPb
  let A:=actualHardyPositiveRegulator T d φ
  let R0:=actualPositiveRegulatorResolvent T d hd φ hφ z hz
  let Q0:=actualPositiveRegulatorResolvent T d hd ψ
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz
  let Az:D→ₗ[ℂ]H:=A-z • (actualHardyDerivativeDomain T).subtype
  have hLeft:∀ y:D,R (Az y)=y:=R0.left
  have hRight:∀ x:H,Az ⟨Q x,Q0.dom x⟩+(d:ℂ) • K (Q x)=x:=by
    intro x
    let f:D:=⟨Q x,Q0.dom x⟩
    have hK:K (f:H)=actualHardyToeplitz T P f:=actual_bounded_Toeplitz_agrees_domain T P M (norm_nonneg _) hPb f
    have he:=Q0.right x
    change actualHardyPositiveRegulator T d ψ f-z • (f:H)=x at he
    change A f-z • (f:H)+(d:ℂ) • K (f:H)=x
    rw [hK,←he]
    unfold A ψ actualHardyPositiveRegulator
    simp only [LinearMap.add_apply,LinearMap.smul_apply,actual_hardy_toeplitz_symbol_add T,
      actual_hardy_toeplitz_symbol_smul T]
    change _=(d:ℂ) • actualHardyDerivative T f+
      (actualHardyToeplitz T φ f+(d:ℂ) • actualHardyToeplitz T P f)-z • (f:H)
    abel
  have hDiff:=actual_resolvent_perturbation_norm D Az K R Q (d:ℂ) Q0.dom hLeft hRight
  have hR:‖R‖≤1/|z.im|:=actual_positive_regulator_resolvent_norm T d hd φ hφ z hz
  have hQ:‖Q‖≤1/|z.im|:=actual_positive_regulator_resolvent_norm T d hd ψ
      (actual_hardy_regulator_compressed_symbol_real T a ha d φ hφ) z hz
  have hK:‖K‖≤M:=actual_hardy_bounded_toeplitz_opNorm T P M (norm_nonneg _) hPb
  rw [Complex.norm_real,Real.norm_of_nonneg hd.le] at hDiff
  calc
    _≤d*‖R‖*‖K‖*‖Q‖:=hDiff
    _≤d*(1/|z.im|)*M*(1/|z.im|):=by gcongr
    _=d*M/|z.im|^2:=by ring

#print axioms BOActual.actual_hardy_bounded_toeplitz_opNorm
#print axioms BOActual.actual_positive_physical_schur_perturbation
end BOActual
