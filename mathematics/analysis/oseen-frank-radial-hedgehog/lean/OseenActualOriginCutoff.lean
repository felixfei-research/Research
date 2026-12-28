import OseenActualPuncturedWeakGradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Real Set Filter MeasureTheory
noncomputable section
namespace OseenRecovery

def originBump : ContDiffBump (0:Vec3) := ⟨1,2,by norm_num,by norm_num⟩
def cutoffScale (n:ℕ) :ℝ := (n:ℝ)+1
def cutoff (n:ℕ) (y:Vec3) := 1-originBump (cutoffScale n • y)
def cutoffTest (n:ℕ) (φ:Vec3→ℝ) (y:Vec3) := cutoff n y*φ y

theorem scalePos (n:ℕ) : 0<cutoffScale n := by unfold cutoffScale; positivity

theorem cutoffBounds (n:ℕ) (y:Vec3) : 0≤cutoff n y ∧ cutoff n y≤1 := by
  unfold cutoff
  exact ⟨sub_nonneg.mpr originBump.le_one,sub_le_self _ originBump.nonneg⟩

theorem cutoff_smooth (n:ℕ) : ContDiff ℝ 1 (cutoff n) := by
  unfold cutoff
  apply contDiff_const.sub
  exact originBump.contDiff.comp (by fun_prop)

theorem cutoffTest_smooth (n:ℕ) {φ:Vec3→ℝ} (hφ:ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (cutoffTest n φ) := (cutoff_smooth n).mul hφ

theorem cutoffTest_support (n:ℕ) {φ:Vec3→ℝ} (hφ:tsupport φ⊆euclideanUnitBall) :
    tsupport (cutoffTest n φ)⊆euclideanUnitBall \ {0} := by
  have hz:∀ᶠ y in nhds (0:Vec3),cutoffTest n φ y=0 := by
    filter_upwards [Metric.ball_mem_nhds (0:Vec3) (inv_pos.mpr (scalePos n))] with y hy
    have hh:‖y‖<(cutoffScale n)⁻¹:=by simpa [Metric.mem_ball,dist_zero_right] using hy
    have hb:originBump (cutoffScale n • y)=1 := by
      apply originBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (scalePos n)]
      change cutoffScale n*‖y‖≤1
      exact (mul_le_mul_of_nonneg_left hh.le (scalePos n).le).trans_eq (mul_inv_cancel₀ (scalePos n).ne')
    simp [cutoffTest,cutoff,hb]
  have h0:0∉tsupport (cutoffTest n φ):=notMem_tsupport_iff_eventuallyEq.mpr hz
  intro y hy
  refine ⟨hφ (tsupport_mul_subset_right hy),?_⟩
  intro hh
  have he:y=0:=hh
  exact h0 (he ▸ hy)

theorem cutoffTest_compact (n:ℕ) {φ:Vec3→ℝ} (hφ:HasCompactSupport φ) : HasCompactSupport (cutoffTest n φ) := hφ.mul_left

theorem cutoffDerivative (n:ℕ) (y v:Vec3) :
    fderiv ℝ (cutoff n) y v = -cutoffScale n * fderiv ℝ originBump (cutoffScale n • y) v := by
  have h1 := (hasFDerivAt_id (𝕜:=ℝ) y).const_smul (cutoffScale n)
  have h2 := (originBump.contDiff (n:=1)).differentiable (by norm_num) (cutoffScale n • y)
  have h3 := h2.hasFDerivAt.comp y h1
  have h4 := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).sub h3
  rw [show fderiv ℝ (cutoff n) y = _ from h4.fderiv]
  simp

theorem bumpDerivativeZero (y v:Vec3) (hy:2<‖y‖) : fderiv ℝ originBump y v=0 := by
  have hh:y∉tsupport (originBump:Vec3→ℝ) := by
    rw [originBump.tsupport_eq,Metric.mem_closedBall,dist_zero_right]
    exact not_le.mpr hy
  have h: (originBump:Vec3→ℝ) =ᶠ[nhds y] 0:=notMem_tsupport_iff_eventuallyEq.mp hh
  rw [h.fderiv_eq]
  simp

theorem cutoffEventuallyOne (y:Vec3) (hy:y≠0) :
    ∀ᶠ n in atTop, cutoff n y=1 ∧ ∀ v, fderiv ℝ (cutoff n) y v=0 := by
  have hnorm:0<‖y‖:=norm_pos_iff.mpr hy
  obtain ⟨m,hm⟩:=exists_nat_gt (2/‖y‖)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hscale:2<cutoffScale n*‖y‖ := by
    have hcast:(m:ℝ)≤n:=by exact_mod_cast hn
    have hmt:2<(m:ℝ)*‖y‖ :=(div_lt_iff₀ hnorm).mp hm
    unfold cutoffScale
    nlinarith only [hmt,mul_nonneg (sub_nonneg.mpr hcast) hnorm.le,hnorm]
  have hnorm' : 2<‖cutoffScale n • y‖:=by rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (scalePos n)]
  constructor
  · unfold cutoff
    have hb:originBump (cutoffScale n • y)=0:=originBump.zero_of_le_dist (by simpa [originBump,dist_zero_right] using hnorm'.le)
    simp [hb]
  · intro v; rw [cutoffDerivative,bumpDerivativeZero _ _ hnorm',mul_zero]

theorem radiusSqNormBound (y:Vec3) : radius y^2≤3*‖y‖^2 := by
  have h (i:Fin 3): (y i)^2≤‖y‖^2:=by
    have hh:=norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at hh
    exact (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg y)] using hh))
  rw [radius,Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])]
  unfold vdot
  nlinarith only [h 0,h 1,h 2]

theorem ballNormLeOne (y:Vec3) (hy:y∈euclideanUnitBall) : ‖y‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i; rw [Real.norm_eq_abs]
  change vdot y y<1 at hy
  unfold vdot at hy
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;> nlinarith only [hy,sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]

theorem uniformCutoffDerivativeBound (v:Vec3) :
    ∃ C≥0,∀ n (y:Vec3),y∈euclideanUnitBall→y≠0→|fderiv ℝ (cutoff n) y v|≤C*radialPenalty y := by
  have hD:Continuous (fun y=>fderiv ℝ originBump y v):=(originBump.contDiff (n:=1)).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hc:HasCompactSupport (fun y=>fderiv ℝ originBump y v):=(originBump.hasCompactSupport.fderiv ℝ).comp_left (g:=fun L:Vec3→L[ℝ]ℝ=>L v) rfl
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuous hD
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  refine ⟨(3/2)*M,by positivity,?_⟩
  intro n y hy h0
  rw [cutoffDerivative,abs_mul,abs_neg,abs_of_pos (scalePos n)]
  by_cases hlarge:2<‖cutoffScale n • y‖
  · rw [bumpDerivativeZero _ _ hlarge,abs_zero,mul_zero]
    unfold radialPenalty
    positivity
  · have hsmall:cutoffScale n*‖y‖≤2:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scalePos n)] at hlarge
      exact le_of_not_gt hlarge
    have hr:0<radius y:=ballRadiusPositive y h0
    have hnorm:0<‖y‖:=norm_pos_iff.mpr h0
    have hr2 : radius y^2≤3*‖y‖ := (radiusSqNormBound y).trans (by nlinarith only [mul_nonneg hnorm.le (sub_nonneg.mpr (ballNormLeOne y hy))])
    have hs : cutoffScale n*radius y^2≤6 := by
      have hh:=mul_le_mul_of_nonneg_left hr2 (scalePos n).le
      nlinarith only [hh,hsmall]
    have hM' := hM (cutoffScale n • y)
    rw [Real.norm_eq_abs] at hM'
    calc
      _ ≤ cutoffScale n*M:=mul_le_mul_of_nonneg_left hM' (scalePos n).le
      _ ≤ (3/2)*M*radialPenalty y := by
        unfold radialPenalty
        rw [←mul_div_assoc]
        apply (le_div_iff₀ (sq_pos_of_pos hr)).2
        nlinarith only [mul_le_mul_of_nonneg_right hs hM0]

#print axioms cutoffTest_support
#print axioms uniformCutoffDerivativeBound
end OseenRecovery
