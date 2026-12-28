import OseenActualSmallTwist
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem cartExteriorRadial (T γ l0 l r r0 N:ℝ) (y:Vec3) (hy:1≤radius y) :
    cartField T γ l0 l r r0 N y=radialCartesian y := by
  have ht:cartTime y≤0:=neg_nonpos.mpr (Real.log_nonneg hy)
  unfold cartField
  split
  · rfl
  · funext i
    simp [physicalParams,polarParams,A,B,C,α,D,radialAmp,radialComp,azimuthComp,scheduleA,scheduleB,ht]

theorem cartExteriorDerivative (T γ l0 l r r0 N:ℝ) (y:Vec3) (hy:1<radius y) :
    Jcart T γ l0 l r r0 N y=radialGradient y := by
  have hh:∀ᶠ z in nhds y,1<radius z:=radius_continuous.continuousAt.eventually (Ioi_mem_nhds hy)
  have he:cartField T γ l0 l r r0 N =ᶠ[nhds y] radialCartesian := by
    filter_upwards [hh] with z hz
    exact cartExteriorRadial T γ l0 l r r0 N z hz.le
  unfold Jcart radialGradient
  rw [he.fderiv_eq]

theorem radiusScale (s:ℝ) (y:Vec3) (hs:0<s) : radius (s • y)=s*radius y := by
  unfold radius vdot
  simp only [Pi.smul_apply,smul_eq_mul]
  have he:(s*y 0)*(s*y 0)+(s*y 1)*(s*y 1)+(s*y 2)*(s*y 2)=s^2*(y 0*y 0+y 1*y 1+y 2*y 2):=by ring
  rw [he,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]

theorem radialScale (s:ℝ) (y:Vec3) (hs:0<s) : radialCartesian (s • y)=radialCartesian y := by
  funext i
  unfold radialCartesian
  rw [radiusScale s y hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ hs.ne']

theorem radialGradientScale (s:ℝ) (y:Vec3) (hs:0<s) (hy:y≠0) :
    radialGradient y=fun i j=>s*radialGradient (s • y) i j := by
  have hr:radius y≠0:=(ballRadiusPositive y hy).ne'
  have hr':radius (s • y)≠0:=by rw [radiusScale s y hs]; exact mul_ne_zero hs.ne' hr
  funext i j
  unfold radialGradient
  rw [radialCartesianEntry y hr,radialCartesianEntry (s • y) hr',radiusScale s y hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hs.ne',hr]
  <;> ring

#print axioms cartExteriorRadial
#print axioms cartExteriorDerivative
#print axioms radialGradientScale
end OseenRecovery
