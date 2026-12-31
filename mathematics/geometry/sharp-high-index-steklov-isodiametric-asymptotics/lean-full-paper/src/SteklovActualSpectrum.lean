import SteklovHarmonicProjection
import SteklovGenericPhysicalSpectrum
import SteklovZeroGradient
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

def steklovActualSpectralData (K : DiameterAlignedBody) :=
  @steklovGenericPhysicalSpectrum (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (inferInstanceAs (CompleteSpace (steklovEnergySpace K))) (inferInstanceAs (CompleteSpace (SteklovTraceL2 K)))
    (steklovEnergyTrace K) (steklov_energy_trace_compact K (Classical.choose_spec K.solid))
    (steklovHarmonicInfinite K (Classical.choose_spec K.solid)) (steklov_energy_trace_norm K)

def steklovActualEigenvalue (K : DiameterAlignedBody) (n : ℕ) : ℝ :=
  ((steklovActualSpectralData K).μ n)⁻¹-1
def steklovActualEigenfunction (K : DiameterAlignedBody) (n : ℕ) : steklovH1 K :=
  (steklovEnergyEquiv K).symm ((steklovActualSpectralData K).v n)

theorem steklov_actual_eigenvalue_nonneg (K : DiameterAlignedBody) (n : ℕ) :
    0≤steklovActualEigenvalue K n := by
  unfold steklovActualEigenvalue
  exact sub_nonneg.mpr ((one_le_inv₀ ((steklovActualSpectralData K).positive n)).2 ((steklovActualSpectralData K).upper n))
theorem steklov_actual_eigenvalue_monotone (K : DiameterAlignedBody) :
    Monotone (steklovActualEigenvalue K) := by
  intro n m h
  unfold steklovActualEigenvalue
  exact sub_le_sub_right (inv_le_inv₀ ((steklovActualSpectralData K).positive n) ((steklovActualSpectralData K).positive m) |>.2
    ((steklovActualSpectralData K).ordered h)) _

theorem steklov_energy_inner_actual (K : DiameterAlignedBody) (u v : steklovH1 K) :
    ⟪steklovEnergyEquiv K u,steklovEnergyEquiv K v⟫_ℝ =
      ⟪steklovDxMap K u.val,steklovDxMap K v.val⟫_ℝ+
      ⟪steklovDyMap K u.val,steklovDyMap K v.val⟫_ℝ+
      ⟪steklovTraceMap K u.val,steklovTraceMap K v.val⟫_ℝ := rfl

theorem steklov_actual_weak_eigen (K : DiameterAlignedBody) (n : ℕ) (u : steklovH1 K) :
    let v:=steklovActualEigenfunction K n
    ⟪steklovDxMap K v.val,steklovDxMap K u.val⟫_ℝ+
      ⟪steklovDyMap K v.val,steklovDyMap K u.val⟫_ℝ =
      steklovActualEigenvalue K n*⟪steklovTraceMap K v.val,steklovTraceMap K u.val⟫_ℝ := by
  let S:=steklovActualSpectralData K
  let v:=steklovActualEigenfunction K n
  have hv : steklovEnergyEquiv K v=S.v n := (steklovEnergyEquiv K).apply_symm_apply _
  have H:=S.weak n (steklovEnergyEquiv K u)
  rw [←hv,steklov_energy_trace_actual,steklov_energy_trace_actual,steklov_energy_inner_actual] at H
  have hμ:=S.positive n
  change _=((S.μ n)⁻¹-1)*⟪steklovTraceMap K v.val,steklovTraceMap K u.val⟫_ℝ
  field_simp [hμ.ne']
  nlinarith only [H]

theorem steklov_actual_eigen_complement (K : DiameterAlignedBody) (n : ℕ) (u : steklovH1 K)
    (h : ∀ i : Fin n,⟪steklovTraceMap K (steklovActualEigenfunction K i).val,steklovTraceMap K u.val⟫_ℝ=0) :
    0≤‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2-
      steklovActualEigenvalue K n*‖steklovTraceMap K u.val‖^2 := by
  let S:=steklovActualSpectralData K
  have H:=S.complement n (steklovEnergyEquiv K u) (fun i=>by
    have hv : steklovEnergyEquiv K (steklovActualEigenfunction K i)=S.v i :=
      (steklovEnergyEquiv K).apply_symm_apply _
    rw [←hv,steklov_energy_trace_actual,steklov_energy_trace_actual]
    exact h i)
  rw [steklov_energy_trace_actual] at H
  change ‖steklovTraceMap K u.val‖^2≤S.μ n*‖steklovEnergyMap K u.val‖^2 at H
  rw [steklov_energy_norm_sq] at H
  change 0≤_ -((S.μ n)⁻¹-1)*_
  have hμ:=S.positive n
  rw [←mul_le_mul_iff_of_pos_left hμ]
  field_simp [hμ.ne']
  nlinarith only [H]

#print axioms steklovActualSpectralData
#print axioms steklov_actual_eigenvalue_monotone
#print axioms steklov_actual_weak_eigen
#print axioms steklov_actual_eigen_complement
end SharpSteklov
