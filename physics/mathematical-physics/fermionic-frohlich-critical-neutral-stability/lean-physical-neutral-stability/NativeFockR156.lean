import NativeFockR155
import LondonActualGlobalCommonH1Approx
import LondonActualGlobalSpinfulSmoothing

noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev PhysicalJointSpace (ι:Type*)[Fintype ι](n:ℕ):=(ι→PhysSpace)×Sector n

def physicalJointRadiusSq {n:ℕ}(x:PhysicalJointSpace ι n):ℝ:=
  (∑ i:ι,‖x.1 i‖^2)+(∑ j:Fin n,‖x.2 j‖^2)

theorem physical_joint_radiusSq_nonneg {n:ℕ}(x:PhysicalJointSpace ι n):
    0≤physicalJointRadiusSq x:=by
  unfold physicalJointRadiusSq;positivity

theorem physical_joint_normSq_le {n:ℕ}(x:PhysicalJointSpace ι n):
    ‖x‖^2≤physicalJointRadiusSq x:=by
  let R:=physicalJointRadiusSq x
  have hR:0≤R:=physical_joint_radiusSq_nonneg x
  have h1:‖x.1‖≤Real.sqrt R:=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
    intro i
    have h:‖x.1 i‖^2≤R:=by
      unfold R physicalJointRadiusSq
      exact (Finset.single_le_sum (fun a _=>sq_nonneg ‖x.1 a‖) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun a _=>sq_nonneg ‖x.2 a‖)))
    exact (Real.le_sqrt (norm_nonneg _) hR).2 h
  have h2:‖x.2‖≤Real.sqrt R:=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
    intro i
    have h:‖x.2 i‖^2≤R:=by
      unfold R physicalJointRadiusSq
      exact (Finset.single_le_sum (fun a _=>sq_nonneg ‖x.2 a‖) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg (fun a _=>sq_nonneg ‖x.1 a‖)))
    exact (Real.le_sqrt (norm_nonneg _) hR).2 h
  have H:‖x‖≤Real.sqrt R:=by rw [Prod.norm_def];exact max_le h1 h2
  calc
    ‖x‖^2≤(Real.sqrt R)^2:=pow_le_pow_left₀ (norm_nonneg _) H 2
    _=R:=Real.sq_sqrt hR

theorem physical_joint_radiusSq_smooth {n:ℕ}:
    ContDiff ℝ 1 (physicalJointRadiusSq (ι:=ι) (n:=n)):=by
  unfold physicalJointRadiusSq
  apply ContDiff.add
  · exact ContDiff.sum (fun i _=>(contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ PhysSpace i).comp contDiff_fst))
  · exact ContDiff.sum (fun j _=>(contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ PhysSpace j).comp contDiff_snd))

def physicalJointPerm {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    PhysicalJointSpace ι n:=(x.1∘π,x.2∘τ)

theorem physical_joint_radiusSq_perm {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    physicalJointRadiusSq (physicalJointPerm π τ x)=physicalJointRadiusSq x:=by
  unfold physicalJointRadiusSq physicalJointPerm
  change (∑i:ι,‖x.1 (π i)‖^2)+(∑j:Fin n,‖x.2 (τ j)‖^2)=_
  rw [Equiv.sum_comp π (fun i=>‖x.1 i‖^2),Equiv.sum_comp τ (fun j=>‖x.2 j‖^2)]

def physicalJointBump {n:ℕ}(r:ℝ)(x:PhysicalJointSpace ι n):ℝ:=
  Real.smoothTransition (1-physicalJointRadiusSq x/r^2)

theorem physical_joint_bump_smooth {n:ℕ}(r:ℝ):
    ContDiff ℝ 1 (physicalJointBump (ι:=ι) (n:=n) r):=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (physical_joint_radiusSq_smooth.div_const _))

theorem physical_joint_bump_range {n:ℕ}(r:ℝ)(x:PhysicalJointSpace ι n):
    0≤physicalJointBump r x∧physicalJointBump r x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem physical_joint_bump_zero {n:ℕ}(r:ℝ):
    physicalJointBump r (0:PhysicalJointSpace ι n)=1:=by
  simp [physicalJointBump,physicalJointRadiusSq,Real.smoothTransition.one_of_one_le]

theorem physical_joint_bump_support {n:ℕ}(r:ℝ)(hr:0<r)(x:PhysicalJointSpace ι n)(hx:r≤‖x‖):
    physicalJointBump r x=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  have H:r^2≤physicalJointRadiusSq x:=(pow_le_pow_left₀ hr.le hx 2).trans (physical_joint_normSq_le x)
  have Hd:1≤physicalJointRadiusSq x/r^2:=(le_div_iff₀ (by positivity)).2 (by simpa using H)
  linarith only [Hd]

theorem physical_joint_bump_compact {n:ℕ}(r:ℝ)(hr:0<r):
    HasCompactSupport (physicalJointBump (ι:=ι) (n:=n) r):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhysicalJointSpace ι n) r)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  exact hx (physical_joint_bump_support r hr x (le_of_not_ge h))

theorem physical_joint_bump_perm {n:ℕ}(r:ℝ)(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    physicalJointBump r (physicalJointPerm π τ x)=physicalJointBump r x:=by
  unfold physicalJointBump
  rw [physical_joint_radiusSq_perm]

local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

def physicalJointMollifier {n:ℕ}(r:ℝ)(x:PhysicalJointSpace ι n):ℝ:=
  (∫ y,physicalJointBump r y ∂physicalSectorMeasure ι n)⁻¹*physicalJointBump r x

theorem physical_joint_mollifier_properties {n:ℕ}(r:ℝ)(hr:0<r):
    ContDiff ℝ 1 (physicalJointMollifier (ι:=ι) (n:=n) r)∧
    HasCompactSupport (physicalJointMollifier (ι:=ι) (n:=n) r)∧
    (∀x:PhysicalJointSpace ι n,0≤physicalJointMollifier r x)∧
    (∫x,physicalJointMollifier r x ∂physicalSectorMeasure ι n)=1∧
    (∀x:PhysicalJointSpace ι n,r≤‖x‖→physicalJointMollifier r x=0):=by
  let μ:=physicalSectorMeasure ι n
  have hC:=physical_joint_bump_smooth (ι:=ι) (n:=n) r
  have hS:=physical_joint_bump_compact (ι:=ι) (n:=n) r hr
  have hI:Integrable (physicalJointBump (ι:=ι) (n:=n) r) μ:=hC.continuous.integrable_of_hasCompactSupport hS
  have hm:0<∫y,physicalJointBump r y ∂μ:=by
    apply integral_pos_of_integrable_nonneg_nonzero hC.continuous hI (fun x=>(physical_joint_bump_range r x).1) (x:=0)
    rw [physical_joint_bump_zero];norm_num
  refine ⟨contDiff_const.mul hC,hS.comp_left (g:=fun t:ℝ=>(∫y,physicalJointBump r y ∂μ)⁻¹*t) (by simp),?_,?_,?_⟩
  · intro x;exact mul_nonneg (inv_nonneg.mpr hm.le) (physical_joint_bump_range r x).1
  · unfold physicalJointMollifier
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro x hx;simp [physicalJointMollifier,physical_joint_bump_support r hr x hx]

theorem physical_joint_mollifier_perm {n:ℕ}(r:ℝ)(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    physicalJointMollifier r (physicalJointPerm π τ x)=physicalJointMollifier r x:=by
  unfold physicalJointMollifier
  rw [physical_joint_bump_perm]

end NeutralFrohlichFock
