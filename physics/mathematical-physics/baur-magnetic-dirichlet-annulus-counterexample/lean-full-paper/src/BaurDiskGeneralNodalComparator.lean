import BaurDiskRegularNodeFactor

/-! Arbitrary disk endpoint beta at or beyond the affine node.
The true ground transform through that node gives Q≥N, and equality
forces the test to be a constant multiple of the affine solution.
No smooth compact-support restriction on the globally regular C²
radial profiles, and no division singularity at the interior node. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualGeneralDiskQ (m:ℕ) (beta:ℝ) (v:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..beta,p m x*(deriv v x)^2
def actualGeneralDiskN (m:ℕ) (beta:ℝ) (v:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..beta,w m x*(v x)^2

theorem actual_general_affine_ground_transform (m:ℕ) (beta:ℝ) (eta deta:ℝ→ℝ)
    (heta:∀ x,HasDerivAt eta (deta x) x) (he:Continuous eta) (hd:Continuous deta):
    (∫ x in (0:ℝ)..beta,p m x*(actualDiskAffineD m*eta x+actualDiskAffine m x*deta x)^2)-
      (∫ x in (0:ℝ)..beta,w m x*(actualDiskAffine m x*eta x)^2)=
      (∫ x in (0:ℝ)..beta,p m x*(actualDiskAffine m x)^2*(deta x)^2)+
      actualDiskAffineBoundary m eta beta-actualDiskAffineBoundary m eta 0:=by
  have hg:Continuous (actualDiskAffine m):=by unfold actualDiskAffine;fun_prop
  have hiQ:IntervalIntegrable (fun x=>p m x*(actualDiskAffineD m*eta x+actualDiskAffine m x*deta x)^2) volume 0 beta:=
    ((p_continuous m).mul (((continuous_const.mul he).add (hg.mul hd)).pow 2)).intervalIntegrable _ _
  have hiN:IntervalIntegrable (fun x=>w m x*(actualDiskAffine m x*eta x)^2) volume 0 beta:=
    ((w_continuous m).mul ((hg.mul he).pow 2)).intervalIntegrable _ _
  have hiC:IntervalIntegrable (fun x=>p m x*(actualDiskAffine m x)^2*(deta x)^2) volume 0 beta:=
    (((p_continuous m).mul (hg.pow 2)).mul (hd.pow 2)).intervalIntegrable _ _
  have hF:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>actual_disk_affine_ground_derivative m eta deta x (heta x)) ((hiQ.sub hiN).sub hiC)
  rw [intervalIntegral.integral_sub (hiQ.sub hiN) hiC,intervalIntegral.integral_sub hiQ hiN] at hF
  linarith

theorem actual_general_disk_nodal_identity (m:ℕ) (beta:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v)
    (hnode:v (actualDiskNode m)=0) (houter:v beta=0):
    actualGeneralDiskQ m beta v-actualGeneralDiskN m beta v=
      ∫ x in (0:ℝ)..beta,p m x*(actualDiskAffine m x)^2*(actualDiskNodeFactorD (actualDiskNode m) v x)^2:=by
  let eta:=actualDiskNodeFactor (actualDiskNode m) v
  let deta:=actualDiskNodeFactorD (actualDiskNode m) v
  have heq:∀ x,actualDiskAffine m x*eta x=v x:=actual_disk_factor_identity m v (hv.of_le (by norm_num)) hnode
  have he:∀ x,HasDerivAt eta (deta x) x:=actual_regular_node_factor_deriv _ v hv
  have hec:=actual_regular_node_factor_continuous (actualDiskNode m) v hv
  have hdc:=actual_regular_node_factorD_continuous (actualDiskNode m) v hv
  have hdeq(x:ℝ):actualDiskAffineD m*eta x+actualDiskAffine m x*deta x=deriv v x:=by
    have hh:HasDerivAt (fun y=>actualDiskAffine m y*eta y)
      (actualDiskAffineD m*eta x+actualDiskAffine m x*deta x) x:=
      (actual_disk_affine_derivative m x).mul (he x)
    rw [show (fun y=>actualDiskAffine m y*eta y)=v from funext heq] at hh
    exact hh.deriv.symm
  have h:=actual_general_affine_ground_transform m beta eta deta he hec hdc
  simp_rw [heq,hdeq] at h
  have hb:actualDiskAffineBoundary m eta beta=0:=by
    unfold actualDiskAffineBoundary
    calc
      _=p m beta*actualDiskAffineD m*(actualDiskAffine m beta*eta beta)*eta beta:=by ring
      _=0:=by rw [heq,houter];ring
  rw [actual_disk_affine_boundary_zero_origin m eta,hb,add_zero,sub_zero] at h
  exact h

theorem actual_general_disk_nodal_ge (m:ℕ) (beta:ℝ) (hbeta:0≤beta) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v)
    (hnode:v (actualDiskNode m)=0) (houter:v beta=0):
    actualGeneralDiskN m beta v≤actualGeneralDiskQ m beta v:=by
  have h:=actual_general_disk_nodal_identity m beta v hv hnode houter
  apply sub_nonneg.mp
  rw [h]
  apply intervalIntegral.integral_nonneg hbeta
  intro x hx
  have hx0:0≤x:=hx.1
  unfold p
  positivity

theorem actual_affine_ne_zero_off_node (m:ℕ) (x:ℝ) (hx:x≠actualDiskNode m):actualDiskAffine m x≠0:=by
  intro h
  unfold actualDiskAffine at h
  have h1:x/actualDiskNode m=1:=by linarith
  have he:= (div_eq_iff (actual_disk_node_pos m).ne').mp h1
  exact hx (by simpa using he)

theorem actual_deriv_zero_interval_endpoints (f df:ℝ→ℝ) (hf:Continuous f)
    (hd:∀ x,HasDerivAt f (df x) x) (l u:ℝ) (hlu:l≤u)
    (hzero:∀ x∈Ioo l u,df x=0):f l=f u:=by
  rcases lt_or_eq_of_le hlu with hlt|heq
  · obtain ⟨x,hx,he⟩:=exists_deriv_eq_slope f hlt hf.continuousOn
      (fun x _=>(hd x).differentiableAt.differentiableWithinAt)
    rw [(hd x).deriv,hzero x hx] at he
    have hsub: f u-f l=0:=by
      exact (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (Ne.symm hlt.ne))
    linarith
  · rw [heq]

/-- Equality in the nodal ground transform forces a single affine
multiple on both halves. Continuity of the integral quotient at
the node prevents independently chosen multiples on either side. -/
theorem actual_general_disk_nodal_equality_affine (m:ℕ) (beta:ℝ) (hb:actualDiskNode m≤beta)
    (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v) (hnode:v (actualDiskNode m)=0) (houter:v beta=0)
    (hQN:actualGeneralDiskQ m beta v≤actualGeneralDiskN m beta v):
    ∃ C:ℝ,∀ x∈Icc 0 beta,v x=C*actualDiskAffine m x:=by
  let c:=actualDiskNode m
  let eta:=actualDiskNodeFactor c v
  let deta:=actualDiskNodeFactorD c v
  have hc:0<c:=actual_disk_node_pos m
  have hbeta:0<beta:=hc.trans_le hb
  have heq:∀ x,actualDiskAffine m x*eta x=v x:=actual_disk_factor_identity m v (hv.of_le (by norm_num)) hnode
  have he:∀ x,HasDerivAt eta (deta x) x:=actual_regular_node_factor_deriv _ v hv
  have hec:=actual_regular_node_factor_continuous c v hv
  have hdc:=actual_regular_node_factorD_continuous c v hv
  let F(x:ℝ):ℝ:=p m x*(actualDiskAffine m x)^2*(deta x)^2
  have hId:=actual_general_disk_nodal_identity m beta v hv hnode houter
  change actualGeneralDiskQ m beta v-actualGeneralDiskN m beta v=(∫ x in (0:ℝ)..beta,F x) at hId
  have hInt:(∫ x in (0:ℝ)..beta,F x)≤0:=by linarith
  have hFc:Continuous F:=((p_continuous m).mul ((show Continuous (actualDiskAffine m) by unfold actualDiskAffine;fun_prop).pow 2)).mul (hdc.pow 2)
  have hzero(x:ℝ)(hx:x∈Ioo 0 beta)(hxc:x≠c):deta x=0:=by
    by_contra hn
    have hF:0<F x:=by
      unfold F
      have hp:0<p m x:=mul_pos (pow_pos hx.1 _) (Real.exp_pos _)
      exact mul_pos (mul_pos hp (sq_pos_of_ne_zero (actual_affine_ne_zero_off_node m x hxc))) (sq_pos_of_ne_zero hn)
    have hi:0<∫ t in (0:ℝ)..beta,F t:=intervalIntegral.integral_pos hbeta hFc.continuousOn
      (fun t ht=>by have ht0:0≤t:=ht.1.le; unfold F p;positivity) ⟨x,⟨hx.1.le,hx.2.le⟩,hF⟩
    exact (not_lt_of_ge hInt) hi
  refine ⟨eta c,?_⟩
  intro x hx
  have hη:eta x=eta c:=by
    rcases le_total x c with h|h
    · exact actual_deriv_zero_interval_endpoints eta deta hec he x c h
        (fun t ht=>hzero t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hb⟩ ht.2.ne)
    · symm
      exact actual_deriv_zero_interval_endpoints eta deta hec he c x h
        (fun t ht=>hzero t ⟨hc.trans ht.1,ht.2.trans_le hx.2⟩ ht.1.ne')
  rw [←heq,hη,mul_comm]

theorem actual_general_disk_nodal_strict (m:ℕ) (beta:ℝ) (hb:actualDiskNode m<beta)
    (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v) (hnode:v (actualDiskNode m)=0) (houter:v beta=0)
    (hN:0<actualGeneralDiskN m beta v):
    actualGeneralDiskN m beta v<actualGeneralDiskQ m beta v:=by
  by_contra! h
  obtain ⟨C,hC⟩:=actual_general_disk_nodal_equality_affine m beta hb.le v hv hnode houter h
  have hb0:0<beta:=(actual_disk_node_pos m).trans hb
  have h0:C*actualDiskAffine m beta=0:=(hC beta ⟨hb0.le,le_rfl⟩).symm.trans houter
  have hc:= (mul_eq_zero.mp h0).resolve_right (actual_affine_ne_zero_off_node m beta hb.ne')
  have hN0:actualGeneralDiskN m beta v=0:=by
    unfold actualGeneralDiskN
    calc
      _=∫ x in (0:ℝ)..beta,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb0.le] at hx
        simp [hC x hx,hc]
      _=0:=intervalIntegral.integral_zero
  exact hN.ne' hN0

#print axioms BaurAnnulus.actual_general_affine_ground_transform
#print axioms BaurAnnulus.actual_general_disk_nodal_identity
#print axioms BaurAnnulus.actual_general_disk_nodal_ge
#print axioms BaurAnnulus.actual_affine_ne_zero_off_node
#print axioms BaurAnnulus.actual_deriv_zero_interval_endpoints
#print axioms BaurAnnulus.actual_general_disk_nodal_equality_affine
#print axioms BaurAnnulus.actual_general_disk_nodal_strict
end BaurAnnulus
