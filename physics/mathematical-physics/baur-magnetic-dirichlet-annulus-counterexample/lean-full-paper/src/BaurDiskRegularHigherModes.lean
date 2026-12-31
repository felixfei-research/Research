import BaurDiskGeneralNodalComparator

/-! In a regular radial sector, the actual ODE gives diagonal
weighted form identities on orthogonal eigenfunctions. The nodal
ground comparison excludes a second orthogonal eigenfunction at
or below one for any beta at or beyond m+1. At equality beta=m+1,
both profiles would be multiples of the same affine solution.
This is the higher-radial-mode gap needed in the general disk sort. -/
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualGeneralDiskCrossN (m:ℕ) (beta:ℝ) (v f:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..beta,w m x*v x*f x
def actualGeneralDiskCrossQ (m:ℕ) (beta:ℝ) (v f:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..beta,p m x*deriv v x*deriv f x

theorem actual_regular_eigen_cross_QN (m:ℕ) (beta nu mu:ℝ) (hb:0<beta)
    (E:ActualRegularRadialEigen m beta nu) (F:ActualRegularRadialEigen m beta mu):
    actualGeneralDiskCrossQ m beta E.v F.v=nu*actualGeneralDiskCrossN m beta E.v F.v:=by
  have hd(x:ℝ)(hx:x∈uIcc 0 beta):HasDerivAt (fun x=>p m x*E.dv x*F.v x)
      (p m x*E.dv x*F.dv x-nu*(w m x*E.v x*F.v x)) x:=by
    have hx':x∈Icc 0 beta:=by rwa [uIcc_of_le hb.le] at hx
    have h:=((physical_p_derivative m x).mul (E.deriv_dv x hx')).mul (F.deriv_v x hx')
    have he:=E.ode x hx'
    unfold ActualRadialEigenODE at he
    convert h using 1
    simp only [Pi.mul_apply]
    rw [he]
    ring
  have hQ:IntervalIntegrable (fun x=>p m x*E.dv x*F.dv x) volume 0 beta:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    exact ((p_continuous m).continuousOn.mul E.cont_dv).mul F.cont_dv
  have hN:IntervalIntegrable (fun x=>w m x*E.v x*F.v x) volume 0 beta:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    exact ((w_continuous m).continuousOn.mul E.cont_v).mul F.cont_v
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hQ.sub (hN.const_mul nu))
  rw [intervalIntegral.integral_sub hQ (hN.const_mul nu),intervalIntegral.integral_const_mul] at h
  have hb0:p m 0=0:=by simp [p,pow_succ]
  rw [F.outer,mul_zero,hb0,zero_mul,zero_mul,sub_zero] at h
  have hq:actualGeneralDiskCrossQ m beta E.v F.v=∫ x in (0:ℝ)..beta,p m x*E.dv x*F.dv x:=by
    unfold actualGeneralDiskCrossQ
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb.le] at hx
    change p m x*deriv E.v x*deriv F.v x=p m x*E.dv x*F.dv x
    rw [(E.deriv_v x hx).deriv,(F.deriv_v x hx).deriv]
  rw [hq]
  unfold actualGeneralDiskCrossN
  linarith

theorem actual_regular_eigen_QN (m:ℕ) (beta nu:ℝ) (hb:0<beta)
    (E:ActualRegularRadialEigen m beta nu):
    actualGeneralDiskQ m beta E.v=nu*actualGeneralDiskN m beta E.v:=by
  have h:=actual_regular_eigen_cross_QN m beta nu nu hb E E
  have hq:actualGeneralDiskCrossQ m beta E.v E.v=actualGeneralDiskQ m beta E.v:=by
    unfold actualGeneralDiskCrossQ actualGeneralDiskQ
    apply intervalIntegral.integral_congr
    intro x hx
    change p m x*deriv E.v x*deriv E.v x=p m x*(deriv E.v x)^2
    ring
  have hN:actualGeneralDiskCrossN m beta E.v E.v=actualGeneralDiskN m beta E.v:=by
    unfold actualGeneralDiskCrossN actualGeneralDiskN
    apply intervalIntegral.integral_congr
    intro x hx
    change w m x*E.v x*E.v x=w m x*(E.v x)^2
    ring
  rwa [hq,hN] at h

theorem actual_positive_regular_eigen_norm_pos (m:ℕ) (beta nu:ℝ) (hb:0<beta)
    (E:ActualPositiveRadialEigen m beta nu):0<actualGeneralDiskN m beta E.v:=by
  unfold actualGeneralDiskN
  apply intervalIntegral.integral_pos hb ((w_continuous m).continuousOn.mul (E.cont_v.pow 2))
  · intro x hx
    exact mul_nonneg (actual_radial_weight_nonneg m x hx.1.le) (sq_nonneg _)
  · refine ⟨beta/2,⟨by linarith,by linarith⟩,?_⟩
    exact mul_pos (actual_radial_weight_pos m _ (by linarith))
      (sq_pos_of_pos (E.positive _ ⟨by linarith,by linarith⟩))

def actualWeightedQuadratic (W v:ℝ→ℝ) (beta:ℝ):ℝ:=∫ x in (0:ℝ)..beta,W x*(v x)^2
def actualWeightedBilinear (W v f:ℝ→ℝ) (beta:ℝ):ℝ:=∫ x in (0:ℝ)..beta,W x*v x*f x

theorem actual_weighted_quad_two_coeff (W f g:ℝ→ℝ) (beta a b:ℝ) (hb:0≤beta)
    (hW:ContinuousOn W (Icc 0 beta)) (hf:ContinuousOn f (Icc 0 beta)) (hg:ContinuousOn g (Icc 0 beta)):
    actualWeightedQuadratic W (fun x=>a*f x-b*g x) beta=
      a^2*actualWeightedQuadratic W f beta-2*a*b*actualWeightedBilinear W f g beta+
      b^2*actualWeightedQuadratic W g beta:=by
  have h1:IntervalIntegrable (fun x=>W x*(f x)^2) volume 0 beta:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact hW.mul (hf.pow 2)
  have h2:IntervalIntegrable (fun x=>W x*f x*g x) volume 0 beta:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (hW.mul hf).mul hg
  have h3:IntervalIntegrable (fun x=>W x*(g x)^2) volume 0 beta:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact hW.mul (hg.pow 2)
  unfold actualWeightedQuadratic actualWeightedBilinear
  have he:(fun x=>W x*(a*f x-b*g x)^2)=
      (fun x=>a^2*(W x*(f x)^2)-(2*a*b)*(W x*f x*g x)+b^2*(W x*(g x)^2)):=by funext x;ring
  rw [he,intervalIntegral.integral_add ((h1.const_mul _).sub (h2.const_mul _)) (h3.const_mul _),
    intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem actual_general_disk_N_two_coeff (m:ℕ) (beta a b:ℝ) (hb:0≤beta) (v f:ℝ→ℝ)
    (hv:Continuous v) (hf:Continuous f):
    actualGeneralDiskN m beta (fun x=>a*v x-b*f x)=
      a^2*actualGeneralDiskN m beta v-2*a*b*actualGeneralDiskCrossN m beta v f+b^2*actualGeneralDiskN m beta f:=
  actual_weighted_quad_two_coeff (w m) v f beta a b hb (w_continuous m).continuousOn hv.continuousOn hf.continuousOn

theorem actual_general_disk_Q_two_coeff (m:ℕ) (beta a b:ℝ) (hb:0≤beta) (v f:ℝ→ℝ)
    (hv:ContDiff ℝ 2 v) (hf:ContDiff ℝ 2 f):
    actualGeneralDiskQ m beta (fun x=>a*v x-b*f x)=
      a^2*actualGeneralDiskQ m beta v-2*a*b*actualGeneralDiskCrossQ m beta v f+b^2*actualGeneralDiskQ m beta f:=by
  have he(x:ℝ):deriv (fun x=>a*v x-b*f x) x=a*deriv v x-b*deriv f x:=
    ((((hv.differentiable (by norm_num)) x).hasDerivAt.const_mul a).sub
      (((hf.differentiable (by norm_num)) x).hasDerivAt.const_mul b)).deriv
  unfold actualGeneralDiskQ actualGeneralDiskCrossQ
  simp_rw [he]
  exact actual_weighted_quad_two_coeff (p m) (deriv v) (deriv f) beta a b hb
    (p_continuous m).continuousOn (hv.continuous_deriv (by norm_num)).continuousOn (hf.continuous_deriv (by norm_num)).continuousOn

/-- Any nonzero regular C² radial eigenfunction orthogonal to the
positive first eigenfunction has eigenvalue >1 at beta≥m+1. The
regularity and weighted orthogonality are standard spectral
realization inputs; the higher mode gap itself is proved here. -/
theorem actual_general_disk_higher_gt_one (m:ℕ) (beta nu mu:ℝ) (hb:actualDiskNode m≤beta)
    (E:ActualPositiveRadialEigen m beta nu) (F:ActualRegularRadialEigen m beta mu)
    (hE:ContDiff ℝ 2 E.v) (hF:ContDiff ℝ 2 F.v)
    (hN:0<actualGeneralDiskN m beta F.v) (hOrth:actualGeneralDiskCrossN m beta E.v F.v=0):
    1<mu:=by
  have hb0:0<beta:=(actual_disk_node_pos m).trans_le hb
  have hNE:=actual_positive_regular_eigen_norm_pos m beta nu hb0 E
  have hEQ:=actual_regular_eigen_QN m beta nu hb0 E.toActualRegularRadialEigen
  have hFQ:=actual_regular_eigen_QN m beta mu hb0 F
  have hCross:=actual_regular_eigen_cross_QN m beta nu mu hb0 E.toActualRegularRadialEigen F
  rw [hOrth,mul_zero] at hCross
  have hnu:=actual_positive_first_le_one m beta nu E hb
  by_contra! hmu
  rcases lt_or_eq_of_le hb with hlt|heq
  · let c:=actualDiskNode m
    let a:=F.v c
    let b:=E.v c
    let g:=fun x:ℝ=>a*E.v x-b*F.v x
    have hbp:0<b:=E.positive c ⟨actual_disk_node_pos m,hlt⟩
    have hgc:g c=0:=by unfold g a b;ring
    have hgu:g beta=0:=by simp [g,E.outer,F.outer]
    have hg:ContDiff ℝ 2 g:=(contDiff_const.mul hE).sub (contDiff_const.mul hF)
    have hn:=actual_general_disk_N_two_coeff m beta a b hb0.le E.v F.v hE.continuous hF.continuous
    change actualGeneralDiskN m beta g=_ at hn
    rw [hOrth,mul_zero,sub_zero] at hn
    have hq:=actual_general_disk_Q_two_coeff m beta a b hb0.le E.v F.v hE hF
    change actualGeneralDiskQ m beta g=_ at hq
    rw [hCross,mul_zero,sub_zero,hEQ,hFQ] at hq
    have hgn:0<actualGeneralDiskN m beta g:=by
      rw [hn]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hNE.le) (mul_pos (sq_pos_of_pos hbp) hN)
    have hbad:actualGeneralDiskQ m beta g≤actualGeneralDiskN m beta g:=by
      rw [hq,hn]
      have h1:nu*actualGeneralDiskN m beta E.v≤actualGeneralDiskN m beta E.v:=by
        simpa using mul_le_mul_of_nonneg_right hnu hNE.le
      have h2:mu*actualGeneralDiskN m beta F.v≤actualGeneralDiskN m beta F.v:=by
        simpa using mul_le_mul_of_nonneg_right hmu hN.le
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    exact (not_lt_of_ge hbad) (actual_general_disk_nodal_strict m beta hlt g hg hgc hgu hgn)
  · have hcE:E.v (actualDiskNode m)=0:=by rw [heq,E.outer]
    have hcF:F.v (actualDiskNode m)=0:=by rw [heq,F.outer]
    have hEbound:actualGeneralDiskQ m beta E.v≤actualGeneralDiskN m beta E.v:=by
      rw [hEQ]
      simpa using mul_le_mul_of_nonneg_right hnu hNE.le
    have hFbound:actualGeneralDiskQ m beta F.v≤actualGeneralDiskN m beta F.v:=by
      rw [hFQ]
      simpa using mul_le_mul_of_nonneg_right hmu hN.le
    obtain ⟨CE,hCE⟩:=actual_general_disk_nodal_equality_affine m beta hb E.v hE hcE E.outer hEbound
    obtain ⟨CF,hCF⟩:=actual_general_disk_nodal_equality_affine m beta hb F.v hF hcF F.outer hFbound
    have hCE1:CE=1:=by
      have hh:=hCE 0 ⟨le_rfl,hb0.le⟩
      rw [E.origin] at hh
      simpa [actualDiskAffine,eq_comm] using hh
    have hRel(x:ℝ)(hx:x∈Icc 0 beta):F.v x=CF*E.v x:=by rw [hCF x hx,hCE x hx,hCE1,one_mul]
    have hM:actualGeneralDiskCrossN m beta E.v F.v=CF*actualGeneralDiskN m beta E.v:=by
      unfold actualGeneralDiskCrossN actualGeneralDiskN
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb0.le] at hx
      change w m x*E.v x*F.v x=CF*(w m x*(E.v x)^2)
      rw [hRel x hx]
      ring
    rw [hOrth] at hM
    have hCf:CF=0:=(mul_eq_zero.mp hM.symm).resolve_right hNE.ne'
    have hZero:actualGeneralDiskN m beta F.v=0:=by
      unfold actualGeneralDiskN
      calc
        _=∫ x in (0:ℝ)..beta,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hb0.le] at hx
          simp [hCF x hx,hCf]
        _=0:=intervalIntegral.integral_zero
    exact hN.ne' hZero

#print axioms BaurAnnulus.actual_regular_eigen_cross_QN
#print axioms BaurAnnulus.actual_regular_eigen_QN
#print axioms BaurAnnulus.actual_positive_regular_eigen_norm_pos
#print axioms BaurAnnulus.actual_weighted_quad_two_coeff
#print axioms BaurAnnulus.actual_general_disk_N_two_coeff
#print axioms BaurAnnulus.actual_general_disk_Q_two_coeff
#print axioms BaurAnnulus.actual_general_disk_higher_gt_one
end BaurAnnulus
