import ScottPositiveSpectatorPair
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def realDirDeriv {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:Space→E)(e:Space)(x:Space):E:=fderiv ℝ G x e

theorem smooth_realDirDeriv_contDiff {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:Space→E)(hG:ContDiff ℝ 2 G)(e:Space):ContDiff ℝ 1 (realDirDeriv G e):=
  (hG.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).clm_apply contDiff_const

theorem smooth_realDirDeriv_support {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:Space→E)(hG:HasCompactSupport G)(e:Space):HasCompactSupport (realDirDeriv G e):=
  hG.fderiv_apply ℝ e

theorem smooth_pairing_one_direction (G:Space→V)(v:Space→ℝ)
    (hG:ContDiff ℝ 2 G)(hS:HasCompactSupport G)(hv:ContDiff ℝ 2 v)(e:Space):
    (∫ x:Space,⟪v x • G x,-realDirDeriv (realDirDeriv G e) e x⟫_ℝ)=
      (∫ x:Space,v x*‖realDirDeriv G e x‖^2)-
      (1/2)*(∫ x:Space,realDirDeriv (realDirDeriv v e) e x*‖G x‖^2) :=by
  let D:=realDirDeriv G e
  let dv:=realDirDeriv v e
  let DD:=realDirDeriv D e
  let ddv:=realDirDeriv dv e
  let g:=fun x:Space=>‖G x‖^2
  let F:=fun x:Space=>v x • G x
  have hG1:ContDiff ℝ 1 G:=hG.of_le (by norm_num)
  have hv1:ContDiff ℝ 1 v:=hv.of_le (by norm_num)
  have hD1:ContDiff ℝ 1 D:=smooth_realDirDeriv_contDiff G hG e
  have hDS:HasCompactSupport D:=smooth_realDirDeriv_support G hS e
  have hdv1:ContDiff ℝ 1 dv:=smooth_realDirDeriv_contDiff v hv e
  have hDD:Continuous DD:=by unfold DD realDirDeriv;exact (hD1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hddv:Continuous ddv:=by unfold ddv realDirDeriv;exact (hdv1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDDS:HasCompactSupport DD:=smooth_realDirDeriv_support D hDS e
  have hF1:ContDiff ℝ 1 F:=hv1.smul hG1
  have hFS:HasCompactSupport F:=hS.smul_left
  have hgS:HasCompactSupport g:=hS.mono' (fun x hx=>by
    apply subset_tsupport
    intro hzero
    exact hx (by simp [g,hzero]))
  have hgC:Continuous g:=hG.continuous.norm.pow 2
  have hDerF:∀ x,realDirDeriv F e x=dv x • G x+v x • D x:=by
    intro x
    have hF:HasFDerivAt v (fderiv ℝ v x) x:=((hv1.differentiable (by norm_num)) x).hasFDerivAt
    have hH:HasFDerivAt G (fderiv ℝ G x) x:=((hG1.differentiable (by norm_num)) x).hasFDerivAt
    unfold realDirDeriv F dv D
    rw [(hF.fun_smul hH).fderiv]
    simp [realDirDeriv,add_comm]
  have hDerg:∀ x,realDirDeriv g e x=2*⟪G x,D x⟫_ℝ:=by
    intro x
    have hH:HasFDerivAt G (fderiv ℝ G x) x:=((hG1.differentiable (by norm_num)) x).hasFDerivAt
    unfold realDirDeriv g D
    rw [hH.norm_sq.fderiv]
    simp [realDirDeriv,two_smul,two_mul]
  have hgD:Differentiable ℝ g:=fun x=>((hG1.differentiable (by norm_num) x).hasFDerivAt.norm_sq).differentiableAt
  have hI {a b:Space→V}(ha:Continuous a)(hb:Continuous b)(hSa:HasCompactSupport a):
      Integrable (fun x=>⟪a x,b x⟫_ℝ):=by
    apply (ha.inner hb).integrable_of_hasCompactSupport
    exact hSa.mono' (fun x hx=>by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  have hFDerC:Continuous (realDirDeriv F e):=by unfold realDirDeriv;exact (hF1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFDerS:HasCompactSupport (realDirDeriv F e):=smooth_realDirDeriv_support F hFS e
  have hp1:Integrable (fun x:Space=>⟪realDirDeriv F e x,D x⟫_ℝ):=hI hFDerC hD1.continuous hFDerS
  have hp2:Integrable (fun x:Space=>⟪F x,DD x⟫_ℝ):=hI hF1.continuous hDD hFS
  have hp3:Integrable (fun x:Space=>⟪F x,D x⟫_ℝ):=hI hF1.continuous hD1.continuous hFS
  have hFirst:=integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B:=innerSL ℝ) (v:=e) hp1 hp2 hp3 (hF1.differentiable (by norm_num)) (hD1.differentiable (by norm_num))
  have h1:(∫ x:Space,⟪F x,-DD x⟫_ℝ)=∫ x:Space,⟪realDirDeriv F e x,D x⟫_ℝ:=by
    simp only [inner_neg_right,integral_neg]
    simpa [realDirDeriv,DD,innerSL_apply] using congrArg Neg.neg hFirst
  have hgDerC:Continuous (realDirDeriv g e):=by
    have he:(realDirDeriv g e)=(fun x=>2*⟪G x,D x⟫_ℝ):=funext hDerg
    rw [he]
    exact continuous_const.mul (hG1.continuous.inner hD1.continuous)
  have hgDerS:HasCompactSupport (realDirDeriv g e):=smooth_realDirDeriv_support g hgS e
  have hQ1:Integrable (fun x:Space=>ddv x*g x):=
    (hddv.mul hgC).integrable_of_hasCompactSupport hgS.mul_left
  have hQ2:Integrable (fun x:Space=>dv x*realDirDeriv g e x):=
    (hdv1.continuous.mul hgDerC).integrable_of_hasCompactSupport hgDerS.mul_left
  have hQ3:Integrable (fun x:Space=>dv x*g x):=
    (hdv1.continuous.mul hgC).integrable_of_hasCompactSupport hgS.mul_left
  have hSecond:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v:=e) hQ1 hQ2 hQ3 (hdv1.differentiable (by norm_num)) hgD
  have hc1:Integrable (fun x:Space=>v x*‖D x‖^2):=by
    have hsc:HasCompactSupport (fun x:Space=>‖D x‖^2):=hDS.mono' (fun x hx=>by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
    exact (hv.continuous.mul (hD1.continuous.norm.pow 2)).integrable_of_hasCompactSupport hsc.mul_left
  have hc2:Integrable (fun x:Space=>dv x*⟪G x,D x⟫_ℝ):=by
    have hsc:HasCompactSupport (fun x:Space=>⟪G x,D x⟫_ℝ):=hS.mono' (fun x hx=>by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
    exact (hdv1.continuous.mul (hG.continuous.inner hD1.continuous)).integrable_of_hasCompactSupport hsc.mul_left
  change (∫ x:Space,⟪F x,-DD x⟫_ℝ)=(∫ x:Space,v x*‖D x‖^2)-(1/2)*(∫ x:Space,ddv x*g x)
  rw [h1]
  simp_rw [hDerF,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [integral_add hc2 hc1]
  change (∫ x:Space,dv x*realDirDeriv g e x)=-(∫ x:Space,ddv x*g x) at hSecond
  simp_rw [hDerg,show ∀ x:Space,dv x*(2*⟪G x,D x⟫_ℝ)=2*(dv x*⟪G x,D x⟫_ℝ) by intro;ring] at hSecond
  rw [integral_const_mul] at hSecond
  linarith

end
end ScottFourier
#print axioms ScottFourier.smooth_pairing_one_direction
