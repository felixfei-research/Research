import SemidiskCircleComparison
import SemidiskNormalization
import SemidiskPhysicalMollifier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel VirasoroDistance
open scoped Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2400000

def radialWeight (R r:ℝ):ℝ := Real.smoothTransition (1-(r/R)^2)
def radialKernel (R:ℝ) (z:Point):ℝ := Real.smoothTransition (1-(z.1^2+z.2^2)/R^2)

theorem radialKernel_smooth (R:ℝ) : ContDiff ℝ ∞ (radialKernel R) := by
  unfold radialKernel
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem radialWeight_nonneg (R r:ℝ) : 0≤radialWeight R r:=Real.smoothTransition.nonneg _
theorem radialWeight_pos {R r:ℝ} (hR:0<R) (hr:0≤r) (h:R>r) : 0<radialWeight R r := by
  apply Real.smoothTransition.pos_of_pos
  have hp:0≤r/R:=div_nonneg hr hR.le
  have hq:r/R<1:=(div_lt_one hR).mpr h
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hq.le)]

theorem radialKernel_nonneg (R:ℝ) (z:Point) : 0≤radialKernel R z:=Real.smoothTransition.nonneg _
theorem radialKernel_zero_outside {R:ℝ} (hR:0<R) (z:Point) (hz:R^2≤z.1^2+z.2^2) :
    radialKernel R z=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H:1≤(z.1^2+z.2^2)/R^2:=(le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa)
  linarith

theorem radialKernel_tsupport {R:ℝ} (hR:0<R) : tsupport (radialKernel R)⊆closedBall 0 R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · by_contra! H
    have hsq:R^2<z.1^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ H hR.le (by decide : (2:ℕ)≠0)
    exact hz (radialKernel_zero_outside hR z (by linarith [sq_nonneg z.2]))
  · by_contra! H
    have hsq:R^2<z.2^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ H hR.le (by decide : (2:ℕ)≠0)
    exact hz (radialKernel_zero_outside hR z (by linarith [sq_nonneg z.1]))

theorem radialKernel_compact {R:ℝ} (hR:0<R) : HasCompactSupport (radialKernel R) :=
  (isCompact_closedBall (0:Point) R).of_isClosed_subset isClosed_closure (radialKernel_tsupport hR)

theorem radialKernel_even (R:ℝ) (z:Point) : radialKernel R (-z)=radialKernel R z := by
  unfold radialKernel
  simp [neg_sq]

theorem radialKernel_polar (R r θ:ℝ) : radialKernel R (r • circleE θ)=radialWeight R r := by
  unfold radialKernel radialWeight circleE
  change Real.smoothTransition (1-((r*Real.cos θ)^2+(r*Real.sin θ)^2)/R^2)=_
  rw [show (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 by linear_combination r^2*(Real.sin_sq_add_cos_sq θ)]
  rw [div_pow]

theorem radial_kernel_shift (f:Point→ℝ) (R:ℝ) (x:Point) :
    smoothConvolution (radialKernel R) f x=∫ z,radialKernel R z*f (x+z) := by
  rw [smoothConvolution_apply,←integral_add_left_eq_self (fun y=>f y*radialKernel R (x-y)) x]
  apply integral_congr_ae
  filter_upwards with z
  rw [show x-(x+z)=-z by abel,radialKernel_even]
  ring

theorem circleMean_period_rewrite {f:Point→ℝ} (h:Continuous f) (x:Point) (r:ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,f (circlePoint x r θ))=turn*circleMean f x r := by
  let F:ℝ→ℝ:=fun θ=>f (circlePoint x r θ)
  have hper:Function.Periodic F turn:=by
    intro θ
    unfold F circlePoint circleE turn
    rw [Real.sin_add_two_pi,Real.cos_add_two_pi]
  have hT:0<turn:=by unfold turn;positivity
  have H:=hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+turn=Real.pi by unfold turn;ring,zero_add] at H
  unfold circleMean
  rw [←H,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have he:(∫ θ in Ioo (-Real.pi) Real.pi,f (circlePoint x r θ))=
      ∫ θ in Ioc (-Real.pi) Real.pi,f (circlePoint x r θ) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
  rw [he]
  change (∫ θ in Ioc (-Real.pi) Real.pi,F θ)=turn*((∫ θ in Ioc (-Real.pi) Real.pi,F θ)/turn)
  field_simp [hT.ne']

theorem radial_kernel_formula {f:Point→ℝ} (hf:Continuous f) {R:ℝ} (hR:0<R) (x:Point) :
    smoothConvolution (radialKernel R) f x=
      ∫ r in Ioo (0:ℝ) R,r*radialWeight R r*(turn*circleMean f x r) := by
  rw [radial_kernel_shift,←integral_comp_polarCoord_symm]
  let S:=Ioo (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hS:MeasurableSet S:=measurableSet_Ioo.prod measurableSet_Ioo
  have hST:S⊆polarCoord.target:=fun p hp=>⟨hp.1.1,hp.2⟩
  let G(p:Point):ℝ:=p.1*radialWeight R p.1*f (circlePoint x p.1 p.2)
  have hE:(∫ p in polarCoord.target,p.1 • (radialKernel R (polarCoord.symm p)*f (x+polarCoord.symm p)))=
    ∫ p in polarCoord.target,S.indicator G p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    change p.1*(radialKernel R (p.1 • circleE p.2)*f (circlePoint x p.1 p.2))=_
    rw [radialKernel_polar]
    by_cases h:p∈S
    · rw [indicator_of_mem h];dsimp [G];ring
    · rw [indicator_of_notMem h]
      have hr:R≤p.1:=le_of_not_gt (fun hh=>h ⟨⟨hp.1,hh⟩,hp.2⟩)
      have hw:radialWeight R p.1=0:=by
        apply Real.smoothTransition.zero_of_nonpos
        have H:1≤p.1/R:=(le_div_iff₀ hR).mpr (by simpa)
        nlinarith
      rw [hw,zero_mul,mul_zero]
  rw [hE,integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hST]
  have hW:Continuous (radialWeight R) := by unfold radialWeight;fun_prop
  have hG:Continuous G := (continuous_fst.mul (hW.comp continuous_fst)).mul (hf.comp (circlePoint_param_smooth x).continuous)
  have hInt:IntegrableOn G S (volume.prod volume) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ p in S,G p ∂(volume.prod volume))=_
  rw [setIntegral_prod G hInt]
  apply integral_congr_ae
  filter_upwards with r
  change (∫ y in Ioo (-Real.pi) Real.pi,r*radialWeight R r*f (circlePoint x r y))=_
  rw [integral_const_mul,circleMean_period_rewrite hf x r]

#print axioms radialKernel_compact
#print axioms radial_kernel_shift
#print axioms radial_kernel_formula
end SemidiskPhysical
