import ScottBandGraphConvergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators
variable {d:ℕ} {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
set_option maxHeartbeats 1500000

def realDir (g:Space d→V)(e x:Space d):V:=fderiv ℝ g x e

theorem realDir_contDiff (g:Space d→V)(hg:ContDiff ℝ 2 g)(e:Space d):ContDiff ℝ 1 (realDir g e):=
  (hg.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).clm_apply contDiff_const

theorem realDir_support (g:Space d→V)(hg:HasCompactSupport g)(e:Space d):HasCompactSupport (realDir g e):=
  hg.fderiv_apply ℝ e

theorem realDir_scale (g:Space d→V)(hg:ContDiff ℝ 1 g)(a:ℝ)(e x:Space d):
    realDir (fun y=>g (a • y)) e x=a • realDir g e (a • x):=by
  let A:Space d→L[ℝ] Space d:=a • ContinuousLinearMap.id ℝ (Space d)
  have hD:=((hg.differentiable (by norm_num)) (A x)).hasFDerivAt.comp x A.hasFDerivAt
  change (fderiv ℝ (g ∘ A) x) e=_
  rw [hD.fderiv]
  simp [A,realDir]

theorem realDir_const_smul (g:Space d→V)(hg:ContDiff ℝ 1 g)(a:ℝ)(e x:Space d):
    realDir (fun y=>a • g y) e x=a • realDir g e x:=by
  have hD:=((hg.differentiable (by norm_num)) x).hasFDerivAt.const_smul a
  change (fderiv ℝ (a • g) x) e=_
  rw [hD.fderiv]
  rfl

theorem realDir_scale_second (g:Space d→V)(hg:ContDiff ℝ 2 g)(a:ℝ)(e j x:Space d):
    realDir (realDir (fun y=>g (a • y)) j) e x=a^2 • realDir (realDir g j) e (a • x):=by
  have h1:realDir (fun y=>g (a•y)) j=fun y=>a • realDir g j (a•y):=
    funext (realDir_scale g (hg.of_le (by norm_num)) a j)
  have hscaled:ContDiff ℝ 1 (fun y:Space d=>realDir g j (a•y)):=
    (realDir_contDiff g hg j).comp ((contDiff_const :ContDiff ℝ 1 (fun _:Space d=>a)).smul contDiff_id)
  rw [h1,realDir_const_smul _ hscaled]
  rw [realDir_scale _ (realDir_contDiff g hg j),smul_smul,pow_two]

def fixedBump (d:ℕ):ContDiffBump (0:Space d):=⟨1,2,by norm_num,by norm_num⟩
def cutoffScale (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹

def dilatedCutoff (d n:ℕ):Space d→ℝ:=fun x=>fixedBump d (cutoffScale n • x)

theorem cutoff_scale_pos (n:ℕ):0<cutoffScale n:=by unfold cutoffScale;positivity

theorem cutoff_scale_le (n:ℕ):cutoffScale n≤1:=by
  unfold cutoffScale
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem cutoff_nonnegative (n:ℕ)(x:Space d):0≤dilatedCutoff d n x:=(fixedBump d).nonneg

theorem cutoff_le_one (n:ℕ)(x:Space d):dilatedCutoff d n x≤1:=(fixedBump d).le_one

theorem cutoff_smooth (n:ℕ):ContDiff ℝ 2 (dilatedCutoff d n):=
  (fixedBump d).contDiff.comp (contDiff_const.smul contDiff_id)

theorem cutoff_support (n:ℕ):HasCompactSupport (dilatedCutoff d n):=
  (fixedBump d).hasCompactSupport.comp_smul (cutoff_scale_pos n).ne'

theorem cutoff_inner_eventually (x:Space d):∀ᶠ n:ℕ in atTop,‖cutoffScale n • x‖<1:=by
  have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop ‖x‖] with n hn
  rw [norm_smul,Real.norm_of_nonneg (cutoff_scale_pos n).le]
  unfold cutoffScale
  rw [inv_mul_lt_iff₀ (by positivity)]
  simpa using hn

theorem fixed_bump_eq_one (x:Space d)(h:‖x‖<1): (fixedBump d:Space d→ℝ)=ᶠ[𝓝 x] (fun _=>1):=
  (fixedBump d).eventuallyEq_one_of_mem_ball (by simpa [mem_ball,dist_zero_right,fixedBump] using h)

theorem fixed_first_zero (x e:Space d)(h:‖x‖<1):realDir (fixedBump d:Space d→ℝ) e x=0:=by
  unfold realDir
  rw [(fixed_bump_eq_one x h).fderiv_eq]
  simp

theorem fixed_second_zero (x e j:Space d)(h:‖x‖<1):realDir (realDir (fixedBump d:Space d→ℝ) j) e x=0:=by
  have h1:realDir (fixedBump d:Space d→ℝ) j=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [(fixed_bump_eq_one x h).fderiv (𝕜:=ℝ)] with y hy
    unfold realDir
    rw [hy];simp
  change fderiv ℝ (realDir (fixedBump d:Space d→ℝ) j) x e=0
  rw [h1.fderiv_eq];simp

theorem cutoff_eventual_one (x:Space d):∀ᶠ n:ℕ in atTop,dilatedCutoff d n x=1:=by
  filter_upwards [cutoff_inner_eventually x] with n hn
  exact (fixed_bump_eq_one (cutoffScale n•x) hn).eq_of_nhds

theorem cutoff_first_eventual_zero (x e:Space d):∀ᶠ n:ℕ in atTop,realDir (dilatedCutoff d n) e x=0:=by
  filter_upwards [cutoff_inner_eventually x] with n hn
  change realDir (fun y=>fixedBump d (cutoffScale n•y)) e x=0
  rw [realDir_scale _ (fixedBump d).contDiff, fixed_first_zero _ _ hn,smul_zero]

theorem cutoff_second_eventual_zero (x e j:Space d):∀ᶠ n:ℕ in atTop,
    realDir (realDir (dilatedCutoff d n) j) e x=0:=by
  filter_upwards [cutoff_inner_eventually x] with n hn
  change realDir (realDir (fun y=>fixedBump d (cutoffScale n•y)) j) e x=0
  rw [realDir_scale_second _ (fixedBump d).contDiff,fixed_second_zero _ _ _ hn,smul_zero]

theorem cutoff_first_uniform_bound (e:Space d):∃ C:ℝ,0≤C ∧
    ∀ n:ℕ,∀ x:Space d,‖realDir (dilatedCutoff d n) e x‖≤C:=by
  have hC:Continuous (realDir (fixedBump d:Space d→ℝ) e):=(realDir_contDiff _ (fixedBump d).contDiff _).continuous
  obtain ⟨C,hC⟩:=hC.bounded_above_of_compact_support (realDir_support _ (fixedBump d).hasCompactSupport _)
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  refine ⟨C,hC0,?_⟩
  intro n x
  change ‖realDir (fun y=>fixedBump d (cutoffScale n•y)) e x‖≤C
  rw [realDir_scale _ (fixedBump d).contDiff,norm_smul,Real.norm_of_nonneg (cutoff_scale_pos n).le]
  exact (mul_le_mul_of_nonneg_left (hC _) (cutoff_scale_pos n).le).trans
    (by simpa using mul_le_mul_of_nonneg_right (cutoff_scale_le n) hC0)

theorem cutoff_second_uniform_bound (e j:Space d):∃ C:ℝ,0≤C ∧
    ∀ n:ℕ,∀ x:Space d,‖realDir (realDir (dilatedCutoff d n) j) e x‖≤C:=by
  let b:Space d→ℝ:=fixedBump d
  have hb:ContDiff ℝ 1 (realDir b j):=realDir_contDiff b (fixedBump d).contDiff j
  have hC:Continuous (realDir (realDir b j) e):=by
    unfold realDir
    exact (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C,hC⟩:=hC.bounded_above_of_compact_support (realDir_support _ (realDir_support _ (fixedBump d).hasCompactSupport j) e)
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  refine ⟨C,hC0,?_⟩
  intro n x
  change ‖realDir (realDir (fun y=>fixedBump d (cutoffScale n•y)) j) e x‖≤C
  rw [realDir_scale_second _ (fixedBump d).contDiff,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have hs:(cutoffScale n)^2≤1:=by simpa using pow_le_pow_left₀ (cutoff_scale_pos n).le (cutoff_scale_le n) 2
  exact (mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)).trans (by simpa using mul_le_mul_of_nonneg_right hs hC0)

end
end ScottKinetic
#print axioms ScottKinetic.cutoff_smooth
#print axioms ScottKinetic.cutoff_support
#print axioms ScottKinetic.cutoff_first_eventual_zero
#print axioms ScottKinetic.cutoff_second_eventual_zero
#print axioms ScottKinetic.cutoff_first_uniform_bound
#print axioms ScottKinetic.cutoff_second_uniform_bound
