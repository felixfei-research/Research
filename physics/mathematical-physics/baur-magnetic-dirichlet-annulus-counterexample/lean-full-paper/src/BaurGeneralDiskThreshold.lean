import BaurGeneralAnnularEndpoint

/-! The positive regular disk eigenbranch crosses eigenvalue one
exactly at the affine node m+1. This is derived directly from the
actual regular radial ODE and a Lagrange identity with its affine
eigenvalue-one solution. It is not an input comparison of first
eigenvalues. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualAffineEigenLagrange (m:ℕ) (v dv:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*(actualDiskAffine m x*dv x-v x*actualDiskAffineD m)

theorem actual_affine_eigen_lagrange_deriv (m:ℕ) (nu:ℝ) (v dv ddv:ℝ→ℝ) (x:ℝ)
    (hv:HasDerivAt v (dv x) x) (hdv:HasDerivAt dv (ddv x) x)
    (hODE:ActualRadialEigenODE m nu v dv ddv x):
    HasDerivAt (actualAffineEigenLagrange m v dv)
      ((1-nu)*w m x*actualDiskAffine m x*v x) x:=by
  have hp:=physical_p_derivative m x
  have hg:=actual_disk_affine_derivative m x
  have hd:=hp.mul ((hg.mul hdv).sub (hv.mul (hasDerivAt_const x (actualDiskAffineD m))))
  unfold actualAffineEigenLagrange
  convert hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply,mul_zero,add_zero]
  unfold ActualRadialEigenODE at hODE
  have hr:pprime m x*actualDiskAffineD m= -w m x*actualDiskAffine m x:=by
    linarith [actual_disk_affine_residual m x]
  calc
    _=actualDiskAffine m x*(pprime m x*dv x+p m x*ddv x)-v x*(pprime m x*actualDiskAffineD m):=by
      rw [hODE,hr];ring
    _=_:=by ring

theorem actual_affine_eigen_lagrange_identity (m:ℕ) (u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (t:ℝ) (ht:0<t) (htu:t≤u):
    (1-nu)*(∫ x in (0:ℝ)..t,w m x*actualDiskAffine m x*E.v x)=
      actualAffineEigenLagrange m E.v E.dv t:=by
  have hsub:Icc 0 t⊆Icc 0 u:=fun x hx=>⟨hx.1,hx.2.trans htu⟩
  have hg:Continuous (actualDiskAffine m):=by unfold actualDiskAffine;fun_prop
  have hi:IntervalIntegrable (fun x=>w m x*actualDiskAffine m x*E.v x) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact ((w_continuous m).continuousOn.mul hg.continuousOn).mul (E.cont_v.mono hsub)
  have hder(x:ℝ)(hx:x∈uIcc 0 t):HasDerivAt (actualAffineEigenLagrange m E.v E.dv)
      ((1-nu)*(w m x*actualDiskAffine m x*E.v x)) x:=by
    have hx':x∈Icc 0 u:=hsub (by simpa only [uIcc_of_le ht.le] using hx)
    convert actual_affine_eigen_lagrange_deriv m nu E.v E.dv E.ddv x (E.deriv_v x hx') (E.deriv_dv x hx') (E.ode x hx') using 1
    ring
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi.const_mul (1-nu))
  rw [intervalIntegral.integral_const_mul] at h
  have h0:actualAffineEigenLagrange m E.v E.dv 0=0:=by simp [actualAffineEigenLagrange,p,pow_succ]
  rwa [h0,sub_zero] at h

theorem actual_disk_affine_nonneg_before_node (m:ℕ) (x:ℝ) (hx:x≤actualDiskNode m):
    0≤actualDiskAffine m x:=by
  unfold actualDiskAffine
  exact sub_nonneg.mpr ((div_le_one (actual_disk_node_pos m)).mpr hx)

theorem actual_disk_affine_pos_before_node (m:ℕ) (x:ℝ) (hx:x<actualDiskNode m):
    0<actualDiskAffine m x:=by
  unfold actualDiskAffine
  exact sub_pos.mpr ((div_lt_one (actual_disk_node_pos m)).mpr hx)

theorem actual_affine_overlap_positive (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (t:ℝ) (ht:0<t) (htu:t≤u) (htc:t≤actualDiskNode m):
    0<∫ x in (0:ℝ)..t,w m x*actualDiskAffine m x*E.v x:=by
  have hsub:Icc 0 t⊆Icc 0 u:=fun x hx=>⟨hx.1,hx.2.trans htu⟩
  have hg:Continuous (actualDiskAffine m):=by unfold actualDiskAffine;fun_prop
  apply intervalIntegral.integral_pos ht (((w_continuous m).continuousOn.mul hg.continuousOn).mul (E.cont_v.mono hsub))
  · intro x hx
    exact mul_nonneg (mul_nonneg (actual_radial_weight_nonneg m x hx.1.le)
      (actual_disk_affine_nonneg_before_node m x (hx.2.trans htc)))
      (actual_positive_radial_nonneg m u nu E x ⟨hx.1.le,hx.2.trans htu⟩)
  · refine ⟨t/2,⟨by linarith,by linarith⟩,?_⟩
    exact mul_pos (mul_pos (actual_radial_weight_pos m _ (by linarith))
      (actual_disk_affine_pos_before_node m _ (by linarith))) (E.positive _ ⟨by linarith,by linarith⟩)

theorem actual_positive_first_radius_gt_node (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (hu:actualDiskNode m<u):nu<1:=by
  let c:=actualDiskNode m
  have hc:0<c:=actual_disk_node_pos m
  have h:=actual_affine_eigen_lagrange_identity m u nu E.toActualRegularRadialEigen c hc hu.le
  have hI:=actual_affine_overlap_positive m u nu E c hc hu.le le_rfl
  have hv:=E.positive c ⟨hc,hu⟩
  have hp:0<p m c:=by unfold p;positivity
  have hg:actualDiskAffine m c=0:=by unfold actualDiskAffine c; rw [div_self (actual_disk_node_pos m).ne',sub_self]
  have hd:actualDiskAffineD m<0:=div_neg_of_neg_of_pos (by norm_num) (actual_disk_node_pos m)
  have hb:0<actualAffineEigenLagrange m E.v E.dv c:=by
    unfold actualAffineEigenLagrange
    rw [hg,zero_mul,zero_sub]
    exact mul_pos hp (neg_pos.mpr (mul_neg_of_pos_of_neg hv hd))
  have hn:0<(1-nu)*(∫ x in (0:ℝ)..c,w m x*actualDiskAffine m x*E.v x):=h.symm ▸ hb
  exact sub_pos.mp (pos_of_mul_pos_left hn hI.le)

theorem actual_positive_first_radius_eq_node (m:ℕ) (nu:ℝ) (E:ActualPositiveRadialEigen m (actualDiskNode m) nu):
    nu=1:=by
  let c:=actualDiskNode m
  have hc:0<c:=actual_disk_node_pos m
  have h:=actual_affine_eigen_lagrange_identity m c nu E.toActualRegularRadialEigen c hc le_rfl
  have hI:=actual_affine_overlap_positive m c nu E c hc le_rfl le_rfl
  have hg:actualDiskAffine m c=0:=by unfold actualDiskAffine c; rw [div_self (actual_disk_node_pos m).ne',sub_self]
  have hv:E.v c=0:=E.outer
  have hb:actualAffineEigenLagrange m E.v E.dv c=0:=by
    simp [actualAffineEigenLagrange,hg,hv]
  rw [hb] at h
  have h0:= (mul_eq_zero.mp h).resolve_right hI.ne'
  linarith

theorem actual_positive_first_radius_lt_node (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (hu:0<u) (hc:u<actualDiskNode m):1<nu:=by
  have h:=actual_affine_eigen_lagrange_identity m u nu E.toActualRegularRadialEigen u hu le_rfl
  have hI:=actual_affine_overlap_positive m u nu E u hu le_rfl hc.le
  have hp:0<p m u:=by unfold p;positivity
  have hg:=actual_disk_affine_pos_before_node m u hc
  have hd:=actual_positive_radial_deriv_neg m u nu E u hu le_rfl
  have hb:actualAffineEigenLagrange m E.v E.dv u<0:=by
    unfold actualAffineEigenLagrange
    rw [E.outer,zero_mul,sub_zero]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hg hd)
  have hn:(1-nu)*(∫ x in (0:ℝ)..u,w m x*actualDiskAffine m x*E.v x)<0:=h.trans_lt hb
  have hneg:=neg_of_mul_neg_left hn hI.le
  linarith

theorem actual_positive_first_le_one (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (hu:actualDiskNode m≤u):nu≤1:=by
  rcases lt_or_eq_of_le hu with h|h
  · exact (actual_positive_first_radius_gt_node m u nu E h).le
  · subst u
    exact (actual_positive_first_radius_eq_node m nu E).le

#print axioms BaurAnnulus.actual_affine_eigen_lagrange_deriv
#print axioms BaurAnnulus.actual_affine_eigen_lagrange_identity
#print axioms BaurAnnulus.actual_disk_affine_nonneg_before_node
#print axioms BaurAnnulus.actual_disk_affine_pos_before_node
#print axioms BaurAnnulus.actual_affine_overlap_positive
#print axioms BaurAnnulus.actual_positive_first_radius_gt_node
#print axioms BaurAnnulus.actual_positive_first_radius_eq_node
#print axioms BaurAnnulus.actual_positive_first_radius_lt_node
#print axioms BaurAnnulus.actual_positive_first_le_one
end BaurAnnulus
