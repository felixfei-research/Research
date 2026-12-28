import LuRowlettActualScaleEscapeGeometry
open Set Filter Metric Real
open scoped InnerProductSpace
namespace LuRowlettLogPotential

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangent projection into the plane orthogonal to the base normal. -/
def normalOrthogonalProjection (n₀ v:E) := v-⟪v,n₀⟫_ℝ • n₀

theorem normalProjectionSquare (n₀ v:E) (hunit:‖n₀‖=1) :
    ‖normalOrthogonalProjection n₀ v‖^2=‖v‖^2-⟪v,n₀⟫_ℝ^2 := by
  unfold normalOrthogonalProjection
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  ring

/-- Actual derivative lower bound from normal rotation. The tangent condition is
orthogonality to the moving normal, and the operator has inverse norm at most
two whenever the normal differs from the base unit normal by at most one half. -/
theorem normalControlProjectionLower (n n₀ v:E) (hunit:‖n₀‖=1)
    (htan:⟪v,n⟫_ℝ=0) (hclose:‖n₀-n‖≤1/2) :
    ‖v‖≤2*‖normalOrthogonalProjection n₀ v‖ := by
  have hd:⟪v,n₀-n⟫_ℝ=⟪v,n₀⟫_ℝ:=by rw [inner_sub_right,htan,sub_zero]
  have hi:|⟪v,n₀⟫_ℝ|≤‖v‖/2:=by
    rw [←hd]
    exact (abs_real_inner_le_norm _ _).trans (by
      have :=mul_le_mul_of_nonneg_left hclose (norm_nonneg v); linarith)
  have hs:⟪v,n₀⟫_ℝ^2≤‖v‖^2/4:=by
    have h1:=mul_le_mul hi hi (abs_nonneg _) (by positivity : 0≤‖v‖/2)
    rw [←sq,←sq,sq_abs] at h1
    nlinarith
  have he:=normalProjectionSquare n₀ v hunit
  by_contra! hbad
  have hpos:0<‖v‖+2*‖normalOrthogonalProjection n₀ v‖:=by linarith [norm_nonneg (normalOrthogonalProjection n₀ v)]
  have hn:=mul_lt_mul_of_pos_left hbad hpos
  nlinarith only [hs,he,hn,norm_nonneg v,norm_nonneg (normalOrthogonalProjection n₀ v)]

/-- Exact variation along a parameterized geodesic segment, once the actual
normal derivative is bounded. This is the scalar MVT step in the geometry. -/
theorem normalVariationAlongSegment (N N':ℝ→E) (T B:ℝ) (hT:0≤T)
    (hN:∀ t∈Icc (0:ℝ) T,HasDerivWithinAt N (N' t) (Icc 0 T) t)
    (hB:∀ t∈Icc (0:ℝ) T,‖N' t‖≤B) :
    ‖N T-N 0‖≤B*T := by
  have h:= (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hN hB
    (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩) (show T∈Icc 0 T from ⟨hT,le_rfl⟩)
  simpa [Real.norm_eq_abs,abs_of_nonneg hT] using h

#print axioms normalControlProjectionLower
#print axioms normalVariationAlongSegment
end LuRowlettLogPotential
