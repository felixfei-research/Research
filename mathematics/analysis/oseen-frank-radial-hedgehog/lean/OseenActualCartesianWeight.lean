import OseenActualCartesianIBP
open MeasureTheory Set Filter
noncomputable section
namespace OseenStability
def r2 (x:V):ℝ := dot x x
def radius (x:V):ℝ := Real.sqrt (r2 x)
def radial (x:V):V := fun i=>x i/radius x
def weight (x:V):V := fun i=>x i/r2 x

theorem r2_pos (x:V) (hx:x≠0) : 0<r2 x := by
  unfold r2 dot
  have h0 : 0≤x 0*x 0 := mul_self_nonneg _
  have h1 : 0≤x 1*x 1 := mul_self_nonneg _
  have h2 : 0≤x 2*x 2 := mul_self_nonneg _
  by_contra! h
  have he0 : x 0=0 := by nlinarith
  have he1 : x 1=0 := by nlinarith
  have he2 : x 2=0 := by nlinarith
  apply hx
  funext i
  fin_cases i <;> assumption

theorem r2_contDiff : ContDiff ℝ 2 r2 := by unfold r2 dot;fun_prop

theorem radius_pos (x:V) (hx:x≠0) : 0<radius x := Real.sqrt_pos.2 (r2_pos x hx)
theorem radius_sq (x:V) : radius x^2=r2 x := by
  unfold radius r2 dot
  exact Real.sq_sqrt (by nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)])
theorem radial_unit (x:V) (hx:x≠0) : dot (radial x) (radial x)=1 := by
  have hr:radius x≠0:=(radius_pos x hx).ne'
  have hs:=radius_sq x
  simp [r2,dot] at hs
  unfold radial dot
  field_simp [hr]
  nlinarith only [hs]

theorem pd_coord (i j:Fin 3) (x:V) :
    pd (fun y:V=>y i) j x = if i=j then 1 else 0 := by
  unfold pd basis
  rw [(hasFDerivAt_apply i x).fderiv]
  simp [Pi.single_apply]

theorem pd_r2 (j:Fin 3) (x:V) : pd r2 j x=2*x j := by
  have h0:=hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 3) x
  have h1:=hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 3) x
  have h2:=hasFDerivAt_apply (𝕜:=ℝ) (2:Fin 3) x
  have h:=((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  unfold pd r2 dot
  rw [show fderiv ℝ (fun x:V=>x 0*x 0+x 1*x 1+x 2*x 2) x = _ from h.fderiv]
  fin_cases j <;> simp [basis,Pi.single_apply,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring

theorem pd_weight (i j:Fin 3) (x:V) (hx:x≠0) :
    pd (fun y=>weight y i) j x =
      (if i=j then 1 else 0)/r2 x - 2*x i*x j/(r2 x)^2 := by
  have hd := ((r2_contDiff.differentiable (by norm_num) x).hasFDerivAt)
  have hu := hasFDerivAt_apply (𝕜:=ℝ) i x
  have hi := (hasDerivAt_inv (r2_pos x hx).ne').comp_hasFDerivAt x hd
  have h := hu.mul hi
  unfold pd weight
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun y:V=>y i*(r2 y)⁻¹) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply,ContinuousLinearMap.proj_apply]
  rw [← pd, pd_r2]
  simp only [basis,Pi.single_apply]
  ring

theorem weight_div (x:V) (hx:x≠0) :
    (∑ i:Fin 3,pd (fun y=>weight y i) i x)=1/r2 x := by
  simp_rw [pd_weight _ _ x hx]
  simp only [if_true]
  simp only [Fin.sum_univ_three]
  field_simp [(r2_pos x hx).ne']
  unfold r2 dot
  <;> ring

#print axioms pd_weight
#print axioms weight_div
end OseenStability
