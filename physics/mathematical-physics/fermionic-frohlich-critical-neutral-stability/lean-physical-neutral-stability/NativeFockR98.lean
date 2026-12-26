import NativeFockR97

/-! The self short-vector overlap and self radius-residual overlap
vanish exactly by odd/even parity. The remaining scalar self-short
overlap has its exact 1/R scale, which is the only extra scalar cost
needed by the cross-particle IBP decomposition. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal RealInnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem fixed_long_even (z:PhysSpace):fixedRadialLong (-z)=fixedRadialLong z := by
  simp only [fixed_long_literal_unit,norm_neg]

theorem fixed_H_odd (l:Fin 3)(z:PhysSpace):fixedRadialH l (-z)= -fixedRadialH l z:=by
  simp [fixedRadialH,unitRadialH,norm_neg,inner_neg_right]

theorem fixed_D_odd (l:Fin 3)(z:PhysSpace):fixedRadialD l (-z)= -fixedRadialD l z:=by
  simp [fixedRadialD,unitRadialD,norm_neg,inner_neg_right]

theorem fixed_H_long_overlap_zero (l:Fin 3):
    (∫ y,fixedRadialH l y*fixedRadialLong y)=0 := by
  let f:=fun y:PhysSpace=>fixedRadialH l y*fixedRadialLong y
  have he: (fun y=>f (-y))=fun y=> -f y := by
    funext y
    simp [f,fixed_H_odd,fixed_long_even]
  have h:=integral_neg_eq_self (μ:=(volume:Measure PhysSpace)) f
  rw [he,integral_neg] at h
  linarith

theorem fixed_D_long_overlap_zero (l:Fin 3):
    (∫ y,fixedRadialD l y*fixedRadialLong y)=0 := by
  let f:=fun y:PhysSpace=>fixedRadialD l y*fixedRadialLong y
  have he: (fun y=>f (-y))=fun y=> -f y := by
    funext y
    simp [f,fixed_D_odd,fixed_long_even]
  have h:=integral_neg_eq_self (μ:=(volume:Measure PhysSpace)) f
  rw [he,integral_neg] at h
  linarith

theorem actual_self_H_long_overlap_zero (c0 α:ℝ)(hc0:0<c0)(hα:0<α)
    (X:ι→PhysSpace)(hx:Function.Injective X)(i:ι)(l:Fin 3):
    (∫ y,shortHActual c0 α i l X y*fixedEll X c0 α i y)=0:=by
  have hR:0<physicalRadius c0 α i X:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  change (∫ y,scaledShortProfile (physicalRadius c0 α i X) (physicalRadius c0 α i X)⁻¹ (fixedRadialH l) (X i) y*
    scaledShortProfile (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) fixedRadialLong (X i) y)=0
  rw [actual_scaled_profile_pair_integral _ _ _ hR,fixed_H_long_overlap_zero,mul_zero]

theorem actual_self_D_long_overlap_zero (c0 α:ℝ)(hc0:0<c0)(hα:0<α)
    (X:ι→PhysSpace)(hx:Function.Injective X)(i:ι)(l:Fin 3):
    (∫ y,shortDActual c0 α i l X y*fixedEll X c0 α i y)=0:=by
  have hR:0<physicalRadius c0 α i X:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  change (∫ y,scaledShortProfile (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) (fixedRadialD l) (X i) y*
    scaledShortProfile (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) fixedRadialLong (X i) y)=0
  rw [actual_scaled_profile_pair_integral _ _ _ hR,fixed_D_long_overlap_zero,mul_zero]

def selfShortLongConst :ℝ := ∫ y,fixedRadialShort y*fixedRadialLong y

theorem actual_self_S_long_overlap_scale (c0 α:ℝ)(hc0:0<c0)(hα:0<α)
    (X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    (∫ y,shortSActual c0 α i X y*fixedEll X c0 α i y)=
      (physicalRadius c0 α i X)⁻¹*selfShortLongConst:=by
  let R:=physicalRadius c0 α i X
  have hR:0<R:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  change (∫ y,scaledShortProfile R ((R⁻¹)^2) fixedRadialShort (X i) y*
    scaledShortProfile R ((R⁻¹)^2) fixedRadialLong (X i) y)=R⁻¹*selfShortLongConst
  rw [actual_scaled_profile_pair_integral _ _ _ hR]
  unfold selfShortLongConst
  rw [show R⁻¹^2*R⁻¹^2*R^3=R⁻¹ by field_simp [hR.ne']]

theorem actual_self_scalar_IBP_value (P:(ι→PhysSpace)→ℝ)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    crossScalarIBP P c0 α i i X = -P X*(physicalRadius c0 α i X)⁻¹*selfShortLongConst := by
  unfold crossScalarIBP
  have h1:(∫ y,P X*fixedEll X c0 α i y*shortSActual c0 α i X y)=
      P X*(physicalRadius c0 α i X)⁻¹*selfShortLongConst := by
    simp_rw [mul_assoc (P X), mul_comm (fixedEll X c0 α i _),integral_const_mul]
    rw [actual_self_S_long_overlap_scale c0 α hc0 hα X hx i]
  have h2(l:Fin 3):(∫ y,shortDActual c0 α i l X y*(P X*fixedEll X c0 α i y))=0:=by
    simp_rw [show ∀ y,shortDActual c0 α i l X y*(P X*fixedEll X c0 α i y)=
      P X*(shortDActual c0 α i l X y*fixedEll X c0 α i y) from fun y=>by ring,integral_const_mul]
    rw [actual_self_D_long_overlap_zero c0 α hc0 hα X hx i l,mul_zero]
  have h3(l:Fin 3):(∫ y,shortHActual c0 α i l X y*(fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α i y))=0:=by
    simp_rw [show ∀ y,shortHActual c0 α i l X y*(fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α i y)=
      fderiv ℝ P X (electronicDirection i (physBasis l))*(shortHActual c0 α i l X y*fixedEll X c0 α i y) from fun y=>by ring,integral_const_mul]
    rw [actual_self_H_long_overlap_zero c0 α hc0 hα X hx i l,mul_zero]
  simp_rw [h1,h2,h3,mul_zero,Finset.sum_const_zero,add_zero]
  ring

end NeutralFrohlichFock
