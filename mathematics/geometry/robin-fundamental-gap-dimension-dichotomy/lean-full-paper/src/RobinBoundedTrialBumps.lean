import RobinAlignedAxialTrialBounds
import RobinInteriorBumps
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 900000
def boundedTrialCenter (i : Fin 2) : ℝ:=if i=0 then 3/8 else 5/8
def boundedTrialBump (i : Fin 2) : ContDiffBump (boundedTrialCenter i) where
  rIn:=1/64
  rOut:=1/32
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem bounded_trial_bump_smooth (i : Fin 2) : ContDiff ℝ ∞ (boundedTrialBump i : ℝ→ℝ):=(boundedTrialBump i).contDiff
theorem bounded_trial_bump_support (i : Fin 2) {x : ℝ} (hx : boundedTrialBump i x≠0) :
    x∈Icc (1/4:ℝ) (3/4) := by
  have h : x∈Function.support (boundedTrialBump i : ℝ→ℝ):=hx
  rw [(boundedTrialBump i).support_eq] at h
  change dist x (boundedTrialCenter i)<1/32 at h
  rw [Real.dist_eq,abs_lt] at h
  fin_cases i <;> simp [boundedTrialCenter] at h <;> constructor <;> linarith [h.1,h.2]
theorem bounded_trial_bump_disjoint {x : ℝ} :
    boundedTrialBump 0 x * boundedTrialBump 1 x=0 := by
  by_contra H
  have h0 : boundedTrialBump 0 x≠0:=fun h=>H (by simp [h])
  have h1 : boundedTrialBump 1 x≠0:=fun h=>H (by simp [h])
  have h : x∈Function.support (boundedTrialBump 0 : ℝ→ℝ):=h0
  have h' : x∈Function.support (boundedTrialBump 1 : ℝ→ℝ):=h1
  rw [(boundedTrialBump 0).support_eq] at h
  rw [(boundedTrialBump 1).support_eq] at h'
  change dist x (3/8:ℝ)<1/32 at h
  change dist x (5/8:ℝ)<1/32 at h'
  rw [Real.dist_eq,abs_lt] at h h'
  linarith [h.2,h'.1]
theorem bounded_trial_bump_mass_pos (i : Fin 2) :
    0<∫ x in Ioo (0:ℝ) 1,(boundedTrialBump i x)^2 := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_pos zero_lt_one ((bounded_trial_bump_smooth i).continuous.pow 2).continuousOn
    (fun _ _=>sq_nonneg _)
  refine ⟨boundedTrialCenter i,?_,?_⟩
  · fin_cases i <;> norm_num [boundedTrialCenter]
  · have H : boundedTrialBump i (boundedTrialCenter i)=1 := (boundedTrialBump i).one_of_mem_closedBall (mem_closedBall_self (boundedTrialBump i).rIn_pos.le)
    rw [H]; norm_num
theorem bounded_trial_combo_mass (a b : ℝ) :
    (∫ x in Ioo (0:ℝ) 1,(a*boundedTrialBump 0 x+b*boundedTrialBump 1 x)^2)=
      a^2*(∫ x in Ioo (0:ℝ) 1,(boundedTrialBump 0 x)^2)+b^2*(∫ x in Ioo (0:ℝ) 1,(boundedTrialBump 1 x)^2) := by
  have h0 : Integrable (fun x=>(boundedTrialBump 0 x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    ((bounded_trial_bump_smooth 0).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : Integrable (fun x=>(boundedTrialBump 1 x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    ((bounded_trial_bump_smooth 1).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he (x : ℝ) : (a*boundedTrialBump 0 x+b*boundedTrialBump 1 x)^2=
      a^2*(boundedTrialBump 0 x)^2+b^2*(boundedTrialBump 1 x)^2 := by
    have H:=bounded_trial_bump_disjoint (x:=x)
    nlinarith only [congrArg (fun t=>2*a*b*t) H]
  simp_rw [he]
  rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul]
#print axioms bounded_trial_bump_smooth
#print axioms bounded_trial_bump_support
#print axioms bounded_trial_bump_disjoint
#print axioms bounded_trial_bump_mass_pos
#print axioms bounded_trial_combo_mass
end RobinFull
