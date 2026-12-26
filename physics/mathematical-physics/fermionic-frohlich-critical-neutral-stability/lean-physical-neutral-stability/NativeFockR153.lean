import NativeFockR152
import LondonActualSmoothCompactL2Density
import LondonActualWeakDirectionalCore
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (μ:Measure X)[Measure.IsAddHaarMeasure μ]

def physicalScalarTestLp (f:X→ℝ)(hf:ContDiff ℝ 1 f)(hc:HasCompactSupport f):Lp ℝ 2 μ:=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f

def physicalScalarJetLp (f:X→ℝ)(hf:ContDiff ℝ 1 f)(hc:HasCompactSupport f)(v:X):Lp ℝ 2 μ:=
  (((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).toLp
    (fun x=>fderiv ℝ f x v)

def physicalWeakScalarGraph (v:X)(a b:Lp ℝ 2 μ):Prop:=
  ∀ f:X→ℝ,∀ hf:ContDiff ℝ 1 f,∀ hc:HasCompactSupport f,
    inner ℝ b (physicalScalarTestLp μ f hf hc)+inner ℝ a (physicalScalarJetLp μ f hf hc v)=0

theorem physical_scalar_test_deriv_eq (f:X→ℝ)(hf:ContDiff ℝ 1 f)(v x:X):
    deriv (fun t:ℝ=>f (x+t•v)) 0=fderiv ℝ f x v := by
  have hline:HasDerivAt (fun t:ℝ=>x+t•v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have H:HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ)•v):=by simpa using (hf.differentiable le_rfl x).hasFDerivAt
  exact (H.comp_hasDerivAt 0 hline).deriv

theorem actual_weak_scalar_graph_distributional (v:X)(a b:Lp ℝ 2 μ):
    physicalWeakScalarGraph μ v a b ↔ londonWeakDirectional μ v (a:X→ℝ) (b:X→ℝ) := by
  constructor
  · intro h f hf hc
    have H:=h f hf hc
    rw [L2.inner_def,L2.inner_def] at H
    have h1:(∫ x,inner ℝ (b x) ((physicalScalarTestLp μ f hf hc) x) ∂μ)=(∫ x,b x*f x ∂μ):=by
      apply integral_congr_ae
      filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp] with x hx
      change (physicalScalarTestLp μ f hf hc) x=f x at hx
      rw [hx]
      simp [RCLike.inner_apply,mul_comm]
    have h2:(∫ x,inner ℝ (a x) ((physicalScalarJetLp μ f hf hc v) x) ∂μ)=
        (∫ x,a x*fderiv ℝ f x v ∂μ):=by
      apply integral_congr_ae
      filter_upwards [(((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).coeFn_toLp] with x hx
      change (physicalScalarJetLp μ f hf hc v) x=fderiv ℝ f x v at hx
      rw [hx]
      simp [RCLike.inner_apply,mul_comm]
    rw [h1,h2] at H
    simp_rw [physical_scalar_test_deriv_eq f hf v]
    linarith
  · intro h f hf hc
    have H:=h f hf hc
    simp_rw [physical_scalar_test_deriv_eq f hf v] at H
    rw [L2.inner_def,L2.inner_def]
    have h1:(∫ x,inner ℝ (b x) ((physicalScalarTestLp μ f hf hc) x) ∂μ)=(∫ x,b x*f x ∂μ):=by
      apply integral_congr_ae
      filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp] with x hx
      change (physicalScalarTestLp μ f hf hc) x=f x at hx
      rw [hx]
      simp [RCLike.inner_apply,mul_comm]
    have h2:(∫ x,inner ℝ (a x) ((physicalScalarJetLp μ f hf hc v) x) ∂μ)=
        (∫ x,a x*fderiv ℝ f x v ∂μ):=by
      apply integral_congr_ae
      filter_upwards [(((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).coeFn_toLp] with x hx
      change (physicalScalarJetLp μ f hf hc v) x=fderiv ℝ f x v at hx
      rw [hx]
      simp [RCLike.inner_apply,mul_comm]
    rw [h1,h2,H,neg_add_cancel]

theorem physical_weak_scalar_derivative_unique [μ.Regular] (v:X)(a b c:Lp ℝ 2 μ)
    (hb:physicalWeakScalarGraph μ v a b)(hc:physicalWeakScalarGraph μ v a c):b=c := by
  let d:=b-c
  let S:Set (Lp ℝ 2 μ):={f|inner ℝ d f=0}
  have hclosed:IsClosed S:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hD:d∈closure S:=by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f,hf,hfC,hfp,hNear⟩:=actual_london_smooth_compact_L2_dense μ d ε hε
    let F:=physicalScalarTestLp μ f hf hfC
    have hF:F=hfp.toLp f:=by rfl
    have hS:F∈S:=by
      change inner ℝ (b-c) F=0
      rw [inner_sub_left]
      linarith only [hb f hf hfC,hc f hf hfC]
    refine ⟨F,hS,?_⟩
    rw [hF,dist_eq_norm]
    simpa [norm_sub_rev] using hNear
  rw [hclosed.closure_eq] at hD
  have hzero:inner ℝ d d=0:=hD
  have H:d=0:=by rw [real_inner_self_eq_norm_sq] at hzero;exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  exact sub_eq_zero.mp H

end NeutralFrohlichFock
