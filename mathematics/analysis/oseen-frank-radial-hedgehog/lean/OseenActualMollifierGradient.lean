import OseenActualMollifierL2
open MeasureTheory Filter Set ContinuousLinearMap Metric Function
open scoped Convolution
noncomputable section
namespace OseenStability

def reflectTranslate (x:V):V≃ₜ V :=
  { toFun:=fun y=>x-y, invFun:=fun y=>x-y,
    left_inv:=fun y=>sub_sub_cancel x y, right_inv:=fun y=>sub_sub_cancel x y,
    continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop }

theorem pd_reflected (f:V→ℝ) (hf:ContDiff ℝ 1 f) (x y:V) (j:Fin 3):
    pd (fun y=>f (x-y)) j y= -pd f j (x-y) := by
  have h1:HasFDerivAt (fun y:V=>x-y) (-(ContinuousLinearMap.id ℝ V)) y := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id (𝕜:=ℝ) y)
  have h2:=((hf.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y h1).fderiv
  unfold pd
  rw [show fderiv ℝ (fun z=>f (x-z)) y=_ from h2]
  simp

theorem mollify_eq_reverse (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ):
    mollify δ hδ n f=f ⋆[lsmul ℝ ℝ,volume] mollKernel δ hδ n := by
  funext x
  rw [mollify,convolution_eq_swap,convolution_def]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t;change mollKernel δ hδ n (x-t)*f t=f t*mollKernel δ hδ n (x-t)
  ring

theorem mollify_derivative (δ:ℝ) (hδ:0<δ) (n:ℕ) (f g:V→ℝ) (hf:L2mem f) (hg:L2mem g)
    (j:Fin 3) (hw:weakPartial f g j) (x:V):
    pd (mollify δ hδ n f) j x=mollify δ hδ n g x := by
  let K:=mollKernel δ hδ n
  have hK:ContDiff ℝ 1 K:=(mollKernel_smooth δ hδ n).of_le (by norm_num)
  have hKs:HasCompactSupport K:=mollKernel_compact δ hδ n
  have hφ:ContDiff ℝ 1 (fun y=>K (x-y)):=hK.comp (by fun_prop)
  have hφs:HasCompactSupport (fun y=>K (x-y)):=hKs.comp_homeomorph (reflectTranslate x)
  have hi:=hw (fun y=>K (x-y)) hφ hφs
  simp_rw [pd_reflected K hK x _ j,mul_neg,integral_neg,neg_inj] at hi
  have hd:=hKs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (l2_loc f hf) hK x
  unfold pd
  rw [mollify_eq_reverse δ hδ n f,hd.fderiv]
  rw [convolution_precompR_apply _ (l2_loc f hf) (hKs.fderiv ℝ) (hK.continuous_fderiv (by norm_num)) x (basis j)]
  rw [mollify_eq_reverse δ hδ n g]
  simp only [convolution_def,lsmul_apply,smul_eq_mul]
  exact hi

#print axioms mollify_derivative
end OseenStability
