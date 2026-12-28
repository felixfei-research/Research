import LuRowlettActualChartIntegralRescaling
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem orthonormalFrameCombinationNorm (u v:Vector3) (hu:‖u‖=1) (hv:‖v‖=1)
    (huv:⟪u,v⟫_ℝ=0) (a b:ℝ):
    ‖a • u+b • v‖^2=a^2+b^2:=by
  rw [norm_add_sq_real,norm_smul,norm_smul,hu,hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right,huv,mul_zero,mul_zero]
  ring

theorem classicalGradientComponentBound (N:Fin 3→ℂ→ℝ) (e w:ℂ) (i:Fin 3):
    (complexPartial (N i) e w)^2≤‖actualClassicalGradientVector N e w‖^2:=by
  unfold actualClassicalGradientVector
  rw [vector3NormSqSum]
  simp_rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f:=fun j:Fin 3=>(complexPartial (N j) e w)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)

theorem actualUnitNormalComponentBound (N:Fin 3→ℝ) (hN:‖(WithLp.toLp 2 N:Vector3)‖=1) (i:Fin 3):
    |N i|≤1:=by
  have h:=vector3NormSqSum N
  rw [hN] at h
  have he:‖N i‖^2≤∑ j,‖N j‖^2:=Finset.single_le_sum (f:=fun j:Fin 3=>‖N j‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  rw [←h,Real.norm_eq_abs] at he
  nlinarith [abs_nonneg (N i)]

/-- The conformal-coordinate normal derivative estimate is a consequence
of the actual Weingarten frame equations and the Frobenius norm bound on
the second fundamental form. -/
theorem gaussWeingartenCoordinateBound (N:Fin 3→ℂ→ℝ) (z:ℂ) (U V:Vector3)
    (hU:‖U‖=1) (hV:‖V‖=1) (hUV:⟪U,V⟫_ℝ=0)
    (v b11 b12 b21 b22 B:ℝ)
    (hBx:actualClassicalGradientVector N 1 z=Real.exp v • (b11 • U+b12 • V))
    (hBy:actualClassicalGradientVector N Complex.I z=Real.exp v • (b21 • U+b22 • V))
    (hB:b11^2+b12^2+b21^2+b22^2≤B^2):
    ∀ i,(complexPartial (N i) 1 z)^2+(complexPartial (N i) Complex.I z)^2≤B^2*Real.exp (2*v) := by
  intro i
  have hx:=classicalGradientComponentBound N 1 z i
  have hy:=classicalGradientComponentBound N Complex.I z i
  rw [hBx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg v),mul_pow,
    orthonormalFrameCombinationNorm U V hU hV hUV] at hx
  rw [hBy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg v),mul_pow,
    orthonormalFrameCombinationNorm U V hU hV hUV] at hy
  rw [mul_comm 2 v,Real.exp_mul,Real.rpow_two]
  nlinarith only [hx,hy,mul_le_mul_of_nonneg_left hB (sq_nonneg (Real.exp v))]

theorem rescaledNormalDerivativeBound (N:Fin 3→ℂ→ℝ) (r s:ℝ) (hr:0<r) (hs:0<s) (w:ℂ)
    (hN:∀ i,DifferentiableAt ℝ (N i) (r • w))
    (a v B:ℝ) (ha:a=r^2*Real.exp (2*v)/s^2)
    (hB:∀ i,(complexPartial (N i) 1 (r • w))^2+(complexPartial (N i) Complex.I (r • w))^2≤B^2*Real.exp (2*v)):
    ∀ i,(complexPartial (fun z=>N i (r • z)) 1 w)^2+
      (complexPartial (fun z=>N i (r • z)) Complex.I w)^2≤B^2*s^2*a:=by
  intro i
  have hx:=rescaledCoordinatePartial (N i) r 1 1 w (hN i)
  have hy:=rescaledCoordinatePartial (N i) r 1 Complex.I w (hN i)
  have hc:rescaledCoordinate (N i) r 1=(fun z=>N i (r • z)):=by
    funext z; unfold rescaledCoordinate; rw [inv_one,one_mul]
  rw [hc,div_one] at hx hy
  rw [hx,hy,ha]
  have he:B^2*s^2*(r^2*Real.exp (2*v)/s^2)=r^2*(B^2*Real.exp (2*v)):=by field_simp
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left (hB i) (sq_nonneg r)]

#print axioms orthonormalFrameCombinationNorm
#print axioms gaussWeingartenCoordinateBound
#print axioms rescaledNormalDerivativeBound
end
end LuRowlettLogPotential
