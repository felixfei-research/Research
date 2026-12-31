import BaurDiskAffineFactor

/-! Actual real weighted radial disk comparison at dimensionless
outer radius 3. The regular eigenvalue-one affine solution has one
node c=m+1. A genuine smooth factor through that node, not an
assumed pointwise quotient with singular derivative, gives the
ground-state comparison on the closed integration interval. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualDiskQ (m:ℕ) (v:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..3,p m x*(deriv v x)^2
def actualDiskN (m:ℕ) (v:ℝ→ℝ):ℝ:=∫ x in (0:ℝ)..3,w m x*(v x)^2
def actualDiskAffineBoundary (m:ℕ) (η:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*actualDiskAffine m x*actualDiskAffineD m*(η x)^2

theorem actual_disk_affine_ground_derivative (m:ℕ) (η dη:ℝ→ℝ) (x:ℝ)
    (hη:HasDerivAt η (dη x) x):
    HasDerivAt (actualDiskAffineBoundary m η)
      (p m x*(actualDiskAffineD m*η x+actualDiskAffine m x*dη x)^2
        -w m x*(actualDiskAffine m x*η x)^2
        -p m x*(actualDiskAffine m x)^2*(dη x)^2) x:=by
  have hg:=actual_disk_affine_derivative m x
  have hp:=physical_p_derivative m x
  have hD:=(((hp.mul hg).mul_const (actualDiskAffineD m)).mul (hη.pow 2))
  unfold actualDiskAffineBoundary
  convert hD using 1
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one]
  have hr:pprime m x * actualDiskAffineD m = -w m x*actualDiskAffine m x:=by
    linarith [actual_disk_affine_residual m x]
  calc
    _=(pprime m x*actualDiskAffineD m)*(actualDiskAffine m x*(η x)^2)
      +p m x*(actualDiskAffineD m)^2*(η x)^2+
        2*p m x*actualDiskAffine m x*actualDiskAffineD m*η x*dη x:=by rw [hr]; ring
    _=_:=by ring

theorem actual_disk_affine_ground_transform (m:ℕ) (η dη:ℝ→ℝ)
    (hη:∀ x,HasDerivAt η (dη x) x) (he:Continuous η) (hd:Continuous dη):
    (∫ x in (0:ℝ)..3,p m x*(actualDiskAffineD m*η x+actualDiskAffine m x*dη x)^2)-
      (∫ x in (0:ℝ)..3,w m x*(actualDiskAffine m x*η x)^2)=
      (∫ x in (0:ℝ)..3,p m x*(actualDiskAffine m x)^2*(dη x)^2)+
      actualDiskAffineBoundary m η 3-actualDiskAffineBoundary m η 0:=by
  have hg:Continuous (actualDiskAffine m):=by unfold actualDiskAffine; fun_prop
  have hiQ:IntervalIntegrable (fun x=>p m x*(actualDiskAffineD m*η x+actualDiskAffine m x*dη x)^2) volume 0 3:=
    ((p_continuous m).mul (((continuous_const.mul he).add (hg.mul hd)).pow 2)).intervalIntegrable _ _
  have hiN:IntervalIntegrable (fun x=>w m x*(actualDiskAffine m x*η x)^2) volume 0 3:=
    ((w_continuous m).mul ((hg.mul he).pow 2)).intervalIntegrable _ _
  have hiC:IntervalIntegrable (fun x=>p m x*(actualDiskAffine m x)^2*(dη x)^2) volume 0 3:=
    (((p_continuous m).mul (hg.pow 2)).mul (hd.pow 2)).intervalIntegrable _ _
  have hF:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>actual_disk_affine_ground_derivative m η dη x (hη x)) ((hiQ.sub hiN).sub hiC)
  rw [intervalIntegral.integral_sub (hiQ.sub hiN) hiC,intervalIntegral.integral_sub hiQ hiN] at hF
  linarith

theorem actual_disk_affine_boundary_zero_origin (m:ℕ) (η:ℝ→ℝ):
    actualDiskAffineBoundary m η 0=0:=by
  simp [actualDiskAffineBoundary,p,pow_succ]

theorem actual_disk_affine_boundary_zero_outer (m:ℕ) (η:ℝ→ℝ)
    (h:actualDiskAffine m 3*η 3=0):actualDiskAffineBoundary m η 3=0:=by
  unfold actualDiskAffineBoundary
  calc
    _=p m 3*actualDiskAffineD m*(actualDiskAffine m 3*η 3)*η 3:=by ring
    _=0:=by rw [h]; ring

theorem actual_disk_weighted_node_comparator (m:ℕ) (v:ℝ→ℝ)
    (hv:ContDiff ℝ 2 v) (hs:HasCompactSupport v)
    (hnode:v (actualDiskNode m)=0) (houter:v 3=0):
    actualDiskN m v≤actualDiskQ m v:=by
  let η:=actualDiskNodeFactor (actualDiskNode m) v
  let dη:=actualDiskNodeFactorD (actualDiskNode m) v
  have heq:∀ x,actualDiskAffine m x*η x=v x:=actual_disk_factor_identity m v
    (hv.of_le (by norm_num)) hnode
  have hη:∀ x,HasDerivAt η (dη x) x:=actual_disk_node_factor_derivative _ v hv hs
  have hηc:Continuous η:=actual_disk_node_factor_continuous _ v hv hs
  have hdηc:Continuous dη:=actual_disk_node_factorD_continuous _ v hv hs
  have hdeq(x:ℝ):actualDiskAffineD m*η x+actualDiskAffine m x*dη x=deriv v x:=by
    have hh:HasDerivAt (fun y=>actualDiskAffine m y*η y)
      (actualDiskAffineD m*η x+actualDiskAffine m x*dη x) x:=
      (actual_disk_affine_derivative m x).mul (hη x)
    have hx:(fun y=>actualDiskAffine m y*η y)=v:=funext heq
    rw [hx] at hh
    exact hh.deriv.symm
  have h:=actual_disk_affine_ground_transform m η dη hη hηc hdηc
  simp_rw [heq,hdeq] at h
  rw [actual_disk_affine_boundary_zero_origin m η,
    actual_disk_affine_boundary_zero_outer m η ((heq 3).trans houter)] at h
  have hcost:0≤∫ x in (0:ℝ)..3,p m x*(actualDiskAffine m x)^2*(dη x)^2:=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    unfold p
    have hx0:0≤x:=hx.1
    positivity
  unfold actualDiskQ actualDiskN
  linarith

/-- The codimension-one nodal restriction is required only for the two
low disk labels m=0,1; for all m≥2 the node is at or beyond the disk
outer boundary x=3. The test is compactly supported in the scalar
variable on the right, with no vanishing requirement at the origin. -/
def ActualDiskSmoothConstrained (m:ℕ) (v:ℝ→ℝ):Prop:=
  ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ (∀ x≥3,v x=0) ∧
    (m<2→v (actualDiskNode m)=0)

theorem actual_disk_all_constrained_sectors (m:ℕ) (v:ℝ→ℝ)
    (hv:ActualDiskSmoothConstrained m v):actualDiskN m v≤actualDiskQ m v:=by
  refine actual_disk_weighted_node_comparator m v hv.1 hv.2.1 ?_ (hv.2.2.1 3 le_rfl)
  by_cases hm:m<2
  · exact hv.2.2.2 hm
  · apply hv.2.2.1
    unfold actualDiskNode
    have h2:2≤m:=le_of_not_gt hm
    have h2':(2:ℝ)≤(m:ℝ):=by exact_mod_cast h2
    linarith

theorem actual_disk_Q_nonnegative (m:ℕ) (v:ℝ→ℝ):0≤actualDiskQ m v:=by
  unfold actualDiskQ
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  unfold p
  have hx0:0≤x:=hx.1
  positivity

theorem actual_disk_N_nonnegative (m:ℕ) (v:ℝ→ℝ):0≤actualDiskN m v:=by
  unfold actualDiskN
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  unfold w
  have hx0:0≤x:=hx.1
  positivity

#print axioms BaurAnnulus.actual_disk_affine_ground_derivative
#print axioms BaurAnnulus.actual_disk_affine_ground_transform
#print axioms BaurAnnulus.actual_disk_affine_boundary_zero_origin
#print axioms BaurAnnulus.actual_disk_affine_boundary_zero_outer
#print axioms BaurAnnulus.actual_disk_weighted_node_comparator
#print axioms BaurAnnulus.actual_disk_all_constrained_sectors
#print axioms BaurAnnulus.actual_disk_Q_nonnegative
#print axioms BaurAnnulus.actual_disk_N_nonnegative
end BaurAnnulus
