import OseenActualCompactWeakH10
import OseenActualLocalNonminimal
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery

def innerK (a:ℝ):Set V := {x|r2 x≤a}

theorem innerK_compact (a:ℝ) (ha:a<1):IsCompact (innerK a) := by
  have hc:IsClosed (innerK a):=isClosed_le r2_contDiff.continuous continuous_const
  apply (isCompact_closedBall (0:V) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ballNormLeOne x (lt_of_le_of_lt hx ha)

theorem innerK_subset_ball (a:ℝ) (ha:a<1):innerK a⊆Ball := fun _ hx=>lt_of_le_of_lt hx ha

def innerBump (a:ℝ) (ha:0≤a) (ha':a<1):ContDiffBump (0:ℝ) :=
  ⟨(a+1)/2,(a+3)/4,by linarith,by linarith⟩

def insideCutoff (a:ℝ) (ha:0≤a) (ha':a<1) (x:V):ℝ := innerBump a ha ha' (r2 x)

theorem insideCutoff_smooth (a:ℝ) (ha:0≤a) (ha':a<1):
    ContDiff ℝ 1 (insideCutoff a ha ha') :=
  (innerBump a ha ha').contDiff.comp (r2_contDiff.of_le (by norm_num))

theorem insideCutoff_tsupport (a:ℝ) (ha:0≤a) (ha':a<1):
    tsupport (insideCutoff a ha ha')⊆innerK ((a+3)/4) := by
  apply closure_minimal _ (isClosed_le r2_contDiff.continuous continuous_const)
  intro x hx
  by_contra h
  apply hx
  apply (innerBump a ha ha').zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0≤r2 x from dot_self_nonneg x)]
  change ¬r2 x≤(a+3)/4 at h
  exact le_of_lt (lt_of_not_ge h)

theorem insideCutoff_locally_one (a:ℝ) (ha:0≤a) (ha':a<1) (x:V) (hx:x∈innerK a):
    insideCutoff a ha ha'=ᶠ[nhds x] 1 := by
  have hr:r2 x<(a+1)/2:=lt_of_le_of_lt hx (by linarith)
  filter_upwards [r2_contDiff.continuous.continuousAt.eventually (Iio_mem_nhds hr)] with y hy
  apply (innerBump a ha ha').one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0≤r2 y from dot_self_nonneg y)]
  exact hy.le

theorem insideTest (a:ℝ) (ha:0≤a) (ha':a<1) (φ:V→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ):
    ContDiff ℝ 1 (fun x=>insideCutoff a ha ha' x*φ x) ∧
    HasCompactSupport (fun x=>insideCutoff a ha ha' x*φ x) ∧
    tsupport (fun x=>insideCutoff a ha ha' x*φ x)⊆Ball := by
  refine ⟨(insideCutoff_smooth a ha ha').mul hφ,hφc.mul_left,?_⟩
  intro x hx
  apply innerK_subset_ball ((a+3)/4) (by linarith)
  exact insideCutoff_tsupport a ha ha' (tsupport_mul_subset_left hx)

theorem insideTest_same (a:ℝ) (ha:0≤a) (ha':a<1) (φ:V→ℝ) (x:V) (hx:x∈innerK a) (j:Fin 3):
    insideCutoff a ha ha' x*φ x=φ x ∧
    pd (fun x=>insideCutoff a ha ha' x*φ x) j x=pd φ j x := by
  have he: (fun y=>insideCutoff a ha ha' y*φ y)=ᶠ[nhds x]φ := by
    filter_upwards [insideCutoff_locally_one a ha ha' x hx] with y hy
    change insideCutoff a ha ha' y=1 at hy
    simp [hy]
  exact ⟨he.eq_of_nhds,by unfold pd;rw [he.fderiv_eq]⟩
#print axioms insideTest
#print axioms insideTest_same
end OseenStability
