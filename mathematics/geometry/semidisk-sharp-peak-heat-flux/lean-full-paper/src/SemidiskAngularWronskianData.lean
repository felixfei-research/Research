import SemidiskNearZero
import SemidiskGeneralRadialY
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem lip_deriv_bound {A:ℝ→ℝ} {C:NNReal} (hA:LipschitzWith C A) (r:ℝ):
    |deriv A r|≤C := by
  by_cases hd:DifferentiableAt ℝ A r
  · simpa [Real.norm_eq_abs] using hd.hasDerivAt.le_of_lipschitz hA
  · rw [deriv_zero_of_not_differentiableAt hd,abs_zero]
    positivity

theorem actual_angular_deriv_ae {Q:Point→ℝ} {C:NNReal} (hQ:LipschitzWith C Q):
    ∀ᵐ r ∂(volume:Measure ℝ),HasDerivAt (angularMoment Q) (deriv (angularMoment Q) r) r:=by
  filter_upwards [(angularMoment_lipschitz hQ).ae_differentiableAt (μ:=volume)] with r hr
  exact hr.hasDerivAt

theorem actual_angular_W_locallyIntegrable {Q:Point→ℝ} {C:NNReal} (hQ:LipschitzWith C Q) (k:ℝ):
    LocallyIntegrable (angularW (angularMoment Q) (scaledJ k) (deriv (angularMoment Q)) (scaledJ₁ k)) volume := by
  let A:=angularMoment Q
  let J:=scaledJ k
  let Jp:=scaledJ₁ k
  let B:NNReal:=C*⟨Real.pi,Real.pi_pos.le⟩
  have hA:LipschitzWith B A:=angularMoment_lipschitz hQ
  have hJ:Continuous J:=j1_smooth.continuous.comp (continuous_const.mul continuous_id)
  have hJp:Continuous Jp:=continuous_const.mul ((continuous_iff_continuousAt.mpr (fun t=>(j1p_hasDeriv t).continuousAt):Continuous j1p).comp (continuous_const.mul continuous_id))
  rw [locallyIntegrable_iff]
  intro S hS
  have hI:IntegrableOn (fun r:ℝ=>r*J r*deriv A r) S volume:=by
    apply Integrable.mono' (((continuous_id.mul hJ).abs.mul continuous_const).continuousOn.integrableOn_compact hS)
      ((continuous_id.mul hJ).measurable.mul (measurable_deriv A)).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (lip_deriv_bound hA r) (abs_nonneg _)
  have hII:IntegrableOn (fun r:ℝ=>r*Jp r*A r) S volume:=
    ((continuous_id.mul hJp).mul hA.continuous).continuousOn.integrableOn_compact hS
  have hE:angularW A J (deriv A) Jp=(fun r=>r*J r*deriv A r)-(fun r=>r*Jp r*A r):=by
    funext r
    simp only [angularW,Pi.sub_apply]
    ring
  change IntegrableOn (angularW A J (deriv A) Jp) S volume
  rw [hE]
  exact hI.sub hII

theorem actual_angular_W_near {Q:Point→ℝ} {C:NNReal} (hQ:LipschitzWith C Q)
    (h0:Q 0=0) {k j:ℝ} (hk:0<k) (hj:0<j) :
    ∀ ε>0,∃ δ>0,δ<j/k ∧ ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) δ)),
      |angularW (angularMoment Q) (scaledJ k) (deriv (angularMoment Q)) (scaledJ₁ k) r|≤ε := by
  let D:=fun r (_:ℝ)=>deriv (angularMoment Q) r/(2:ℝ)
  have hD(r:ℝ):radialDerivativeMoment D r=deriv (angularMoment Q) r:=by
    unfold radialDerivativeMoment D
    rw [integral_const_mul]
    have H:(∫ θ in Ioo (0:ℝ) Real.pi,Real.sin θ)=2:=by
      rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,integral_sin]
      norm_num
    rw [H]
    ring
  have hA:∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) (j/k)),HasDerivAt (angularMoment Q) (radialDerivativeMoment D r) r:=by
    filter_upwards [(actual_angular_deriv_ae hQ).filter_mono (ae_mono Measure.restrict_le_self)] with r hr
    rwa [hD]
  have hEq:radialDerivativeMoment D=deriv (angularMoment Q):=funext hD
  simpa only [hEq] using actual_wronskian_small_origin Q hQ h0 D hk hj hA

#print axioms lip_deriv_bound
#print axioms actual_angular_deriv_ae
#print axioms actual_angular_W_locallyIntegrable
#print axioms actual_angular_W_near
end SemidiskPhysical
