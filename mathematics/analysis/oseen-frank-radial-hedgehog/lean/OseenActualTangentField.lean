import OseenActualRadialHardy
import OseenActualCartesianTraceIBP
import Mathlib.Analysis.SpecialFunctions.Sqrt
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability

theorem radius_hasFDeriv (x:V) (hx:x≠0) :
    HasFDerivAt radius ((1/(2*radius x)) • fderiv ℝ r2 x) x := by
  exact (Real.hasDerivAt_sqrt (r2_pos x hx).ne').comp_hasFDerivAt x
    ((r2_contDiff.differentiable (by norm_num) x).hasFDerivAt)

theorem pd_radius (x:V) (hx:x≠0) (j:Fin 3) :
    pd radius j x=radial x j := by
  unfold pd radial
  rw [(radius_hasFDeriv x hx).fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [←pd,pd_r2]
  field_simp [(radius_pos x hx).ne']

theorem radial_hasFDeriv (x:V) (hx:x≠0) (i:Fin 3) :
    DifferentiableAt ℝ (fun y=>radial y i) x := by
  unfold radial
  have h1 : DifferentiableAt ℝ (fun y:V=>y i) x :=
    (hasFDerivAt_apply (𝕜:=ℝ) i x).differentiableAt
  simpa only [div_eq_mul_inv] using h1.mul ((radius_hasFDeriv x hx).differentiableAt.fun_inv (radius_pos x hx).ne')

theorem pd_radial (x:V) (hx:x≠0) (i j:Fin 3) :
    pd (fun y=>radial y i) j x=proj (radial x) i j/radius x := by
  have hd := radius_hasFDeriv x hx
  have hdi := (hasDerivAt_inv (radius_pos x hx).ne').comp_hasFDerivAt x hd
  have hu := hasFDerivAt_apply (𝕜:=ℝ) i x
  have h := hu.mul hdi
  unfold pd radial
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun y:V=>y i*(radius y)⁻¹) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply,ContinuousLinearMap.proj_apply]
  rw [←pd,pd_r2]
  simp [proj,radial,basis,Pi.single_apply,div_eq_mul_inv]
  have hr:=radius_pos x hx
  split_ifs <;> field_simp [hr.ne'] <;> ring

theorem pd_dot (f g:V→V) (x:V) (i:Fin 3)
    (hf:∀ j,DifferentiableAt ℝ (fun y=>f y j) x)
    (hg:∀ j,DifferentiableAt ℝ (fun y=>g y j) x) :
    pd (fun y=>dot (f y) (g y)) i x =
      dot (fun j=>pd (fun y=>f y j) i x) (g x)+
      dot (f x) (fun j=>pd (fun y=>g y j) i x) := by
  have hh:=(((hf 0).hasFDerivAt.mul (hg 0).hasFDerivAt).add
     ((hf 1).hasFDerivAt.mul (hg 1).hasFDerivAt)).add
     ((hf 2).hasFDerivAt.mul (hg 2).hasFDerivAt)
  unfold pd dot
  rw [show fderiv ℝ (fun y=>f y 0*g y 0+f y 1*g y 1+f y 2*g y 2) x = _ from hh.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem tangent_derivative (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun y=>v y i))
    (ht:∀ x,dot (radial x) (v x)=0) (x:V) (hx:x≠0) (j:Fin 3) :
    matVec (trans (jet v x)) (radial x) j = -v x j/radius x := by
  have hh := pd_dot radial v x j (fun i=>radial_hasFDeriv x hx i)
    (fun i=>(hs i).differentiable (by norm_num) x)
  have hzero:(fun y=>dot (radial y) (v y))=(fun _ : V=>(0:ℝ)):=funext ht
  rw [hzero] at hh
  have hz : pd (fun _ : V=>(0:ℝ)) j x=0 := by simp [pd]
  rw [hz] at hh
  -- reinsert pointwise partials of the radial field and exploit tangency
  change 0=dot (fun i=>pd (fun y=>radial y i) j x) (v x)+
    dot (radial x) (fun i=>jet v x i j) at hh
  simp_rw [pd_radial x hx] at hh
  have ht' := ht x
  unfold dot at ht'
  fin_cases j <;>
    simp [matVec,trans,dot,proj,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
      show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide] at hh ⊢ <;>
    field_simp [(radius_pos x hx).ne'] at hh ⊢
  · linear_combination -hh + radial x 0*ht'
  · linear_combination -hh + radial x 1*ht'
  · linear_combination -hh + radial x 2*ht'

#print axioms pd_radial
#print axioms tangent_derivative
end OseenStability
