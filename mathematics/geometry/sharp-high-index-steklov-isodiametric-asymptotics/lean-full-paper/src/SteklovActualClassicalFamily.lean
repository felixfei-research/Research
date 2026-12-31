import SteklovSpectrumZeroMode
import SteklovActualSharpIsodiametric
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_actual_lower_complement (K : DiameterAlignedBody) (n : ℕ) :
    K.ActualSteklovLowerComplement (steklovActualEigenvalue K n) n := by
  let φ (i : Fin n):=steklovTraceMap K (steklovActualEigenfunction K i).val
  refine ⟨fun i=>φ i,fun i=>Lp.memLp _,?_⟩
  intro f hf hLip hMom
  obtain ⟨L,hL⟩:=hLip
  obtain ⟨u,_,hTrace,hEn,hMass⟩:=steklov_actual_probe_lift K (Classical.choose_spec K.solid) hL hf
  have h (i : Fin n) : ⟪φ i,steklovTraceMap K u.val⟫_ℝ=0 := by
    rw [L2.inner_def]
    trans ∫ z, f z*φ i z ∂steklovBoundaryVolume K
    · apply integral_congr_ae
      filter_upwards [hTrace] with z hz
      change ((steklovTraceMap K u.val:SteklovTraceL2 K):Plane→ℝ) z*φ i z=_
      rw [hz]
    · exact hMom i
  have H:=steklov_actual_eigen_complement K n u h
  rw [hEn,hMass] at H
  exact H
theorem steklov_actual_classical_family :
    ClassicalPlanarSteklovSpectralFamily steklovActualEigenvalue :=
  ⟨steklov_actual_eigenvalue_pos,steklov_actual_lower_complement⟩
#print axioms steklov_actual_lower_complement
#print axioms steklov_actual_classical_family
end SharpSteklov
