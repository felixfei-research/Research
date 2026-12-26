import ScottGrowingCoreHardyForce

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem compact_pair_integrable (F G:Space→V) (hF:Continuous F) (hG:Continuous G)
    (hs:HasCompactSupport F) : Integrable (fun x=>⟪F x,G x⟫_ℝ) :=by
  apply (hF.inner hG).integrable_of_hasCompactSupport
  exact hs.mono' (fun x hx=>by
    apply subset_tsupport
    intro hz
    exact hx (by simp [hz]))

theorem smooth_green_direction (F U:Space→V)(hF:ContDiff ℝ 1 F)(hU:ContDiff ℝ 2 U)
    (hS:HasCompactSupport F)(e:Space):
    (∫ x:Space,⟪F x,-realDirDeriv (realDirDeriv U e) e x⟫_ℝ)=
      ∫ x:Space,⟪realDirDeriv F e x,realDirDeriv U e x⟫_ℝ :=by
  let D:=realDirDeriv U e
  let DF:=realDirDeriv F e
  have hd:ContDiff ℝ 1 D:=smooth_realDirDeriv_contDiff U hU e
  have hDF:Continuous DF:=(hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDD:Continuous (realDirDeriv D e):=(hd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDFs:HasCompactSupport DF:=smooth_realDirDeriv_support F hS e
  have hI1:=compact_pair_integrable DF D hDF hd.continuous hDFs
  have hI2:=compact_pair_integrable F (realDirDeriv D e) hF.continuous hDD hS
  have hI3:=compact_pair_integrable F D hF.continuous hd.continuous hS
  have hi:=integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B:=innerSL ℝ) (v:=e) hI1 hI2 hI3 (hF.differentiable (by norm_num)) (hd.differentiable (by norm_num))
  simp only [inner_neg_right,integral_neg]
  simpa [realDirDeriv,DF,D,innerSL_apply] using congrArg Neg.neg hi

theorem realDirDeriv_smul_rule (a:Space→ℝ)(U:Space→V)
    (ha:ContDiff ℝ 1 a)(hU:ContDiff ℝ 1 U)(e x:Space):
    realDirDeriv (fun y=>a y • U y) e x =
      realDirDeriv a e x • U x + a x • realDirDeriv U e x :=by
  have hA:HasFDerivAt a (fderiv ℝ a x) x:=((ha.differentiable (by norm_num)) x).hasFDerivAt
  have hH:HasFDerivAt U (fderiv ℝ U x) x:=((hU.differentiable (by norm_num)) x).hasFDerivAt
  unfold realDirDeriv
  rw [(hA.fun_smul hH).fderiv]
  simp [add_comm]

theorem realDirDeriv_square_rule (a:Space→ℝ)(ha:ContDiff ℝ 1 a)(e x:Space):
    realDirDeriv (fun y=>a y*a y) e x = 2*a x*realDirDeriv a e x :=by
  have hA:HasFDerivAt a (fderiv ℝ a x) x:=((ha.differentiable (by norm_num)) x).hasFDerivAt
  unfold realDirDeriv
  change (fderiv ℝ (a*a) x) e = _
  rw [(hA.mul hA).fderiv]
  simp [ContinuousLinearMap.add_apply, mul_comm]
  ring

theorem smooth_cutoff_direction_pointwise (U:Space→V)(a:Space→ℝ)
    (hU:ContDiff ℝ 2 U)(ha:ContDiff ℝ 2 a)(e x:Space):
    ‖realDirDeriv (fun y=>a y • U y) e x‖^2 =
      ⟪realDirDeriv (fun y=>(a y*a y) • U y) e x,realDirDeriv U e x⟫_ℝ +
      (realDirDeriv a e x)^2 * ‖U x‖^2 :=by
  have hU1:ContDiff ℝ 1 U:=hU.of_le (by norm_num)
  have ha1:ContDiff ℝ 1 a:=ha.of_le (by norm_num)
  rw [realDirDeriv_smul_rule a U ha1 hU1 e x,
    realDirDeriv_smul_rule _ U (ha1.mul ha1) hU1 e x,
    realDirDeriv_square_rule a ha1 e x]
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (realDirDeriv U e x) (U x)]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem smooth_cutoff_caccioppoli_direction (U:Space→V)(a:Space→ℝ)
    (hU:ContDiff ℝ 2 U)(hS:HasCompactSupport U)(ha:ContDiff ℝ 2 a)(e:Space):
    (∫ x:Space,⟪a x • U x,-realDirDeriv (realDirDeriv (fun y=>a y • U y) e) e x⟫_ℝ)=
      (∫ x:Space,⟪(a x*a x) • U x,-realDirDeriv (realDirDeriv U e) e x⟫_ℝ)+
      ∫ x:Space,(realDirDeriv a e x)^2 * ‖U x‖^2 :=by
  let f:=fun x=>a x • U x
  let g:=fun x=>(a x*a x) • U x
  have hf:ContDiff ℝ 2 f:=ha.smul hU
  have hg:ContDiff ℝ 2 g:=(ha.mul ha).smul hU
  have hfS:HasCompactSupport f:=hS.smul_left
  have hgS:HasCompactSupport g:=hS.smul_left
  change (∫ x:Space,⟪f x,-realDirDeriv (realDirDeriv f e) e x⟫_ℝ)=
    (∫ x:Space,⟪g x,-realDirDeriv (realDirDeriv U e) e x⟫_ℝ)+
      ∫ x:Space,(realDirDeriv a e x)^2 * ‖U x‖^2
  rw [smooth_green_direction f f (hf.of_le (by norm_num)) hf hfS e,
    smooth_green_direction g U (hg.of_le (by norm_num)) hU hgS e]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [integral_congr_ae (ae_of_all _ (smooth_cutoff_direction_pointwise U a hU ha e))]
  rw [integral_add]
  · exact compact_pair_integrable _ _ (smooth_realDirDeriv_contDiff g hg e).continuous
      (smooth_realDirDeriv_contDiff U hU e).continuous (smooth_realDirDeriv_support g hgS e)
  · apply (((smooth_realDirDeriv_contDiff a ha e).continuous.pow 2).mul (hU.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    apply HasCompactSupport.mul_left
    exact hS.mono' (fun x hx=>by apply subset_tsupport; intro hz; exact hx (by simp [hz]))

theorem smooth_cutoff_caccioppoli (U:Space→V)(a:Space→ℝ)
    (hU:ContDiff ℝ 2 U)(hS:HasCompactSupport U)(ha:ContDiff ℝ 2 a):
    (∫ x:Space,⟪a x • U x,realNegLap (fun y=>a y • U y) x⟫_ℝ)=
      (∫ x:Space,⟪(a x*a x) • U x,realNegLap U x⟫_ℝ)+
      ∫ x:Space,realGradientSq a x * ‖U x‖^2 :=by
  let f:=fun x=>a x • U x
  let g:=fun x=>(a x*a x) • U x
  have hf:ContDiff ℝ 2 f:=ha.smul hU
  have hg:ContDiff ℝ 2 g:=(ha.mul ha).smul hU
  have hfS:HasCompactSupport f:=hS.smul_left
  have hgS:HasCompactSupport g:=hS.smul_left
  have hI1 (i:Fin 3): Integrable (fun x:Space=>⟪f x,-realDirDeriv (realDirDeriv f (tagBasis i)) (tagBasis i) x⟫_ℝ):=
    compact_pair_integrable _ _ hf.continuous
      (((smooth_realDirDeriv_contDiff f hf (tagBasis i)).continuous_fderiv (by norm_num)).clm_apply continuous_const).neg hfS
  have hI2 (i:Fin 3): Integrable (fun x:Space=>⟪g x,-realDirDeriv (realDirDeriv U (tagBasis i)) (tagBasis i) x⟫_ℝ):=
    compact_pair_integrable _ _ hg.continuous
      (((smooth_realDirDeriv_contDiff U hU (tagBasis i)).continuous_fderiv (by norm_num)).clm_apply continuous_const).neg hgS
  have hI3 (i:Fin 3): Integrable (fun x:Space=>(realDirDeriv a (tagBasis i) x)^2*‖U x‖^2):=by
    apply (((smooth_realDirDeriv_contDiff a ha (tagBasis i)).continuous.pow 2).mul (hU.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    apply HasCompactSupport.mul_left
    exact hS.mono' (fun x hx=>by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  change (∫ x:Space,⟪f x,realNegLap f x⟫_ℝ)=
      (∫ x:Space,⟪g x,realNegLap U x⟫_ℝ)+
      ∫ x:Space,realGradientSq a x * ‖U x‖^2
  simp only [realNegLap,realGradientSq,← Finset.sum_neg_distrib,inner_sum,Finset.sum_mul,Real.norm_eq_abs,sq_abs]
  rw [integral_finset_sum _ (fun i _=>hI1 i),integral_finset_sum _ (fun i _=>hI2 i),
      integral_finset_sum _ (fun i _=>hI3 i)]
  simp_rw [show ∀ i:Fin 3,(∫ x:Space,⟪f x,-realDirDeriv (realDirDeriv f (tagBasis i)) (tagBasis i) x⟫_ℝ)=
    (∫ x:Space,⟪g x,-realDirDeriv (realDirDeriv U (tagBasis i)) (tagBasis i) x⟫_ℝ)+
      ∫ x:Space,(realDirDeriv a (tagBasis i) x)^2*‖U x‖^2 from fun i=>smooth_cutoff_caccioppoli_direction U a hU hS ha (tagBasis i)]
  rw [Finset.sum_add_distrib]
end
end ScottFourier
#print axioms ScottFourier.smooth_cutoff_caccioppoli
