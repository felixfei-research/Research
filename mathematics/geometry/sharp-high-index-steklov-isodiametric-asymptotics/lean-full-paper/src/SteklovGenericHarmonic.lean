import EndoOrderedEigenPrefix
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology NNReal
namespace SharpSteklov
open EndoConnected
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
def steklovGenericZero (J : E→L[ℝ] F) : Submodule ℝ E := LinearMap.ker J
instance (J : E→L[ℝ] F) : CompleteSpace (steklovGenericZero J) :=
  (ContinuousLinearMap.isClosed_ker J).completeSpace_coe
def steklovGenericHarmonic (J : E→L[ℝ] F) : Submodule ℝ E :=
  (steklovGenericZero J)ᗮ
instance (J : E→L[ℝ] F) : CompleteSpace (steklovGenericHarmonic J) :=
  (Submodule.isClosed_orthogonal (steklovGenericZero J)).completeSpace_coe
def steklovGenericTrace (J : E→L[ℝ] F) : steklovGenericHarmonic J→L[ℝ] F :=
  J.comp (steklovGenericHarmonic J).subtypeL
theorem steklov_generic_trace_injective (J : E→L[ℝ] F) :
    Function.Injective (steklovGenericTrace J) := by
  intro u v H
  apply sub_eq_zero.mp
  have hz : steklovGenericTrace J (u-v)=0 := by rw [map_sub,H,sub_self]
  let w:=u-v
  have hk : w.val∈steklovGenericZero J := hz
  have HO := (Submodule.mem_orthogonal (steklovGenericZero J) w.val).mp w.property
  exact Subtype.ext (inner_self_eq_zero.mp (HO w.val hk))
def steklovGenericPart (J : E→L[ℝ] F) (u : E) : steklovGenericHarmonic J :=
  ⟨u-(steklovGenericZero J).starProjection u,(steklovGenericZero J).sub_starProjection_mem_orthogonal u⟩
theorem steklov_generic_part_trace (J : E→L[ℝ] F) (u : E) :
    steklovGenericTrace J (steklovGenericPart J u)=J u := by
  have hk : J ((steklovGenericZero J).starProjection u)=0 :=
    (steklovGenericZero J).orthogonalProjection u |>.property
  change J (u-(steklovGenericZero J).starProjection u)=_
  rw [map_sub,hk,sub_zero]
theorem steklov_generic_part_norm (J : E→L[ℝ] F) (u : E) :
    ‖steklovGenericPart J u‖≤‖u‖ := by
  change ‖u-(steklovGenericZero J).starProjection u‖≤‖u‖
  have H := (steklovGenericZero J).starProjection_inner_eq_zero u _ ((steklovGenericZero J).orthogonalProjection u).property
  change ⟪u-(steklovGenericZero J).starProjection u,(steklovGenericZero J).starProjection u⟫_ℝ=0 at H
  have HH : ‖u‖^2=‖u-(steklovGenericZero J).starProjection u‖^2+‖(steklovGenericZero J).starProjection u‖^2 := by
    have E : u=(u-(steklovGenericZero J).starProjection u)+(steklovGenericZero J).starProjection u := by abel
    conv_lhs => rw [E,norm_add_sq_real,H]
    ring
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(steklovGenericZero J).starProjection u‖]) (norm_nonneg _)
theorem steklov_generic_trace_compact (J : E→L[ℝ] F) (hJ : EndoSequentialCompactLinear J) :
    EndoSequentialCompactLinear (steklovGenericTrace J) := by
  intro u hu
  obtain ⟨M,hM⟩:=hu
  exact hJ (fun n=>(u n).val) ⟨M,hM⟩
#print axioms steklov_generic_trace_injective
#print axioms steklov_generic_part_trace
#print axioms steklov_generic_part_norm
#print axioms steklov_generic_trace_compact
end SharpSteklov
