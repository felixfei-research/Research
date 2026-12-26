import ScottGrowingCoreForceBridge

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def hardyField (τ:ℝ)(c e x:Space):ℝ:=⟪x-c,e⟫_ℝ/(coulombR τ c x)^2

theorem hardyField_contDiff {τ:ℝ}(hτ:0<τ)(c e:Space):ContDiff ℝ 1 (hardyField τ c e) :=by
  have h : ContDiff ℝ 1 (fun x:Space=>⟪x-c,e⟫_ℝ):=by
    exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  exact h.div (((coulombR_contDiff hτ c).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).pow 2)
    (fun x=>pow_ne_zero 2 (coulombR_pos hτ c x).ne')

theorem hardyField_derivative {τ:ℝ}(hτ:0<τ)(c e x:Space):
    realDirDeriv (hardyField τ c e) e x=
      ‖e‖^2/(coulombR τ c x)^2-2*⟪x-c,e⟫_ℝ^2/(coulombR τ c x)^4 :=by
  rw [actual_dirDeriv_eq_line _ ((hardyField_contDiff hτ c e).differentiable (by norm_num))]
  have hv:HasDerivAt (fun t:ℝ=>⟪x+t • e-c,e⟫_ℝ) (‖e‖^2) 0 :=by
    simpa [inner_zero_right,real_inner_self_eq_norm_sq] using
      (((line_hasDerivAt x e).sub_const c).inner ℝ (hasDerivAt_const (0:ℝ) e))
  have hr:=coulombR_line_derivative hτ c x e
  have h:=hv.div (hr.fun_pow 2) (by simp only [zero_smul,add_zero];exact pow_ne_zero 2 (coulombR_pos hτ c x).ne')
  unfold hardyField
  convert h.deriv using 1
  simp only [zero_smul,add_zero,Nat.cast_ofNat]
  field_simp [(coulombR_pos hτ c x).ne'] <;> ring

theorem hardy_field_div_lower {τ:ℝ}(hτ:0<τ)(c x:Space):
    1/(coulombR τ c x)^2 ≤ ∑ i:Fin 3,realDirDeriv (hardyField τ c (tagBasis i)) (tagBasis i) x :=by
  have hnorm:∀ i:Fin 3,‖tagBasis i‖=1:=fun i=>(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
  have hsum:∑ i:Fin 3,⟪x-c,tagBasis i⟫_ℝ^2=‖x-c‖^2:=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left (x-c)
  simp_rw [hardyField_derivative hτ,hnorm,one_pow]
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,←Finset.mul_sum,hsum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hR:=coulombR_sq τ c x
  have hp:=coulombR_pos hτ c x
  field_simp [hp] <;> push_cast <;> nlinarith [hR,sq_nonneg τ]

theorem hardy_field_sq_bound {τ:ℝ}(hτ:0<τ)(c x:Space):
    ∑ i:Fin 3,hardyField τ c (tagBasis i) x^2 ≤ 1/(coulombR τ c x)^2 :=by
  have hsum:∑ i:Fin 3,⟪x-c,tagBasis i⟫_ℝ^2=‖x-c‖^2:=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left (x-c)
  unfold hardyField
  simp_rw [div_pow]
  rw [←Finset.sum_div,hsum]
  have hR:=coulombR_sq τ c x
  have hp:=coulombR_pos hτ c x
  field_simp [hp] <;> push_cast <;> nlinarith [hR,sq_nonneg τ]

theorem hardy_smooth_cutoff_IBP (G:Space→V)(hG:ContDiff ℝ 1 G)(hS:HasCompactSupport G)
    {τ:ℝ}(hτ:0<τ)(c:Space)(e:Space):
    (∫ x:Space,realDirDeriv (hardyField τ c e) e x*‖G x‖^2)=
      -(2*(∫ x:Space,hardyField τ c e x*⟪G x,realDirDeriv G e x⟫_ℝ)) :=by
  let b:=hardyField τ c e
  let g:=fun x:Space=>‖G x‖^2
  have hb:=hardyField_contDiff hτ c e
  have hg:ContDiff ℝ 1 g:=ContDiff.norm_sq ℝ hG
  have hgS:HasCompactSupport g:=hS.mono' (fun x hx=>by
    apply subset_tsupport;intro hz;exact hx (by simp [g,hz]))
  have hDerg:∀ x,realDirDeriv g e x=2*⟪G x,realDirDeriv G e x⟫_ℝ:=by
    intro x
    have hF:HasFDerivAt G (fderiv ℝ G x) x:=((hG.differentiable (by norm_num)) x).hasFDerivAt
    unfold realDirDeriv g
    rw [hF.norm_sq.fderiv]
    simp [two_smul,two_mul]
  have hbd:Continuous (realDirDeriv b e):=(hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgd:Continuous (realDirDeriv g e):=(hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgs:HasCompactSupport (realDirDeriv g e):=smooth_realDirDeriv_support g hgS e
  have hI1:Integrable (fun x:Space=>realDirDeriv b e x*g x):=
    (hbd.mul hg.continuous).integrable_of_hasCompactSupport hgS.mul_left
  have hI2:Integrable (fun x:Space=>b x*realDirDeriv g e x):=
    (hb.continuous.mul hgd).integrable_of_hasCompactSupport hgs.mul_left
  have hI3:Integrable (fun x:Space=>b x*g x):=
    (hb.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgS.mul_left
  have h:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=e) hI1 hI2 hI3
    (hb.differentiable (by norm_num)) (hg.differentiable (by norm_num))
  change (∫ x:Space,b x*realDirDeriv g e x)=-(∫ x:Space,realDirDeriv b e x*g x) at h
  simp_rw [hDerg,show ∀ x:Space,b x*(2*⟪G x,realDirDeriv G e x⟫_ℝ)=
    2*(b x*⟪G x,realDirDeriv G e x⟫_ℝ) by intro;ring] at h
  rw [integral_const_mul] at h
  change (∫ x:Space,realDirDeriv b e x*g x)=_
  linarith

end
end ScottFourier
#print axioms ScottFourier.hardy_field_div_lower
#print axioms ScottFourier.hardy_field_sq_bound
#print axioms ScottFourier.hardy_smooth_cutoff_IBP
