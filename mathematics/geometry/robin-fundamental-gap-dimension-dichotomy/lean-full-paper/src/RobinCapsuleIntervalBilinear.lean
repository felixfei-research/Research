import RobinCapsuleIntervalForm
import RobinInteriorWeakHelmholtz
import RobinFixedSmoothTrial
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace Interval
namespace RobinFull
set_option maxHeartbeats 2200000
theorem cap_interval_mass_pair (a:ℝ) (ha:0<a) {f g:Point 1→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g):
    ⟪H1Mass (capIntervalBody a ha).region (H1SmoothValue _ f hf),H1Mass (capIntervalBody a ha).region (H1SmoothValue _ g hg)⟫_ℝ=
      ∫ x in Ioo (-a) a,f (capIntervalCoord.symm x)*g (capIntervalCoord.symm x) := by
  let K:=capIntervalBody a ha
  rw [L2.inner_def,←cap_interval_bulk a ha (fun z=>f z*g z)]
  apply integral_congr_ae
  filter_upwards [H1_smooth_mass_ae K.region f hf,H1_smooth_mass_ae K.region g hg] with z hz hz'
  rw [hz,hz']
  simp [RCLike.inner_apply,mul_comm]
theorem cap_interval_smooth_bilinear (a β:ℝ) (ha:0<a) {f g:Point 1→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g):
    robinBilinear (capIntervalBody a ha) β (H1SmoothValue _ f hf) (H1SmoothValue _ g hg)=
      (∫ x in Ioo (-a) a,deriv (fun y=>f (capIntervalCoord.symm y)) x*deriv (fun y=>g (capIntervalCoord.symm y)) x)+
        β*(f (capIntervalCoord.symm (-a))*g (capIntervalCoord.symm (-a))+f (capIntervalCoord.symm a)*g (capIntervalCoord.symm a)) := by
  let K:=capIntervalBody a ha
  unfold robinBilinear
  rw [Fin.sum_univ_one]
  have H1:⟪partialMap K.region.carrier 0 (H1SmoothValue K.region f hf).val,partialMap K.region.carrier 0 (H1SmoothValue K.region g hg).val⟫_ℝ=
      ∫ z in K.region.carrier,bulkPartial 0 f z*bulkPartial 0 g z:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_partial_ae K.region f hf 0,H1_smooth_partial_ae K.region g hg 0] with z hz hz'
    rw [hz,hz']
    simp [RCLike.inner_apply,mul_comm]
  have H2:⟪H1Trace K (H1SmoothValue K.region f hf),H1Trace K (H1SmoothValue K.region g hg)⟫_ℝ=
      ∫ z,f z*g z ∂surfaceMeasure K:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_trace_ae K f hf,H1_smooth_trace_ae K g hg] with z hz hz'
    rw [hz,hz']
    simp [RCLike.inner_apply,mul_comm]
  rw [H1,H2,cap_interval_bulk a ha,cap_interval_surface_integral a ha (hf.continuous.mul hg.continuous)]
  simp_rw [←cap_interval_deriv f hf,←cap_interval_deriv g hg]
theorem cap_classical_mode_weak {a β lam:ℝ} (ha:0<a) {p:ℝ→ℝ} (hp:ContDiff ℝ 2 p)
    (hode:∀ x∈Icc (-a) a,deriv (deriv p) x= -lam*p x)
    (hL:deriv p (-a)=β*p (-a)) (hR:deriv p a= -β*p a):
    WeakRobinEigen (capIntervalBody a ha) β lam
      (H1SmoothValue _ (p∘capIntervalCoord) ((hp.of_le (by norm_num: (1:WithTop ℕ∞)≤2)).comp capIntervalCoord.toContinuousLinearEquiv.contDiff)) := by
  let K:=capIntervalBody a ha
  let f:=p∘capIntervalCoord
  have hp1:ContDiff ℝ 1 p:=hp.of_le (by norm_num)
  have hf:ContDiff ℝ 1 f:=hp1.comp capIntervalCoord.toContinuousLinearEquiv.contDiff
  let u:=H1SmoothValue K.region f hf
  have hpd:ContDiff ℝ 1 (deriv p):=(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) p from hp)).2.2
  have H (g:Point 1→ℝ) (hg:ContDiff ℝ 1 g):
      robinBilinear K β u (H1SmoothValue K.region g hg)=lam*⟪H1Mass K.region u,H1Mass K.region (H1SmoothValue K.region g hg)⟫_ℝ:=by
    let q:=fun x:ℝ=>g (capIntervalCoord.symm x)
    have hq:ContDiff ℝ 1 q:=hg.comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff
    have E:(fun x=>f (capIntervalCoord.symm x))=p:=by funext x;unfold f;simp
    rw [cap_interval_smooth_bilinear a β ha hf hg,cap_interval_mass_pair a ha hf hg]
    simp_rw [E]
    change (∫ x in Ioo (-a) a,deriv p x*deriv q x)+β*(p (-a)*q (-a)+p a*q a)=lam*(∫ x in Ioo (-a) a,p x*q x)
    have H:=intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:= -a) (b:=a)
      (fun x _=>(hpd.differentiable (by simp) x).hasDerivAt) (fun x _=>(hq.differentiable (by simp) x).hasDerivAt)
      ((hpd.continuous_deriv (by simp)).intervalIntegrable _ _) ((hq.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith:-a≤a),intervalIntegral.integral_of_le (by linarith:-a≤a)] at H
    simp_rw [integral_Ioc_eq_integral_Ioo] at H
    have E2:(∫ x in Ioo (-a) a,deriv (deriv p) x*q x)= -lam*(∫ x in Ioo (-a) a,p x*q x):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hode x (Ioo_subset_Icc_self hx)]
      ring
    rw [E2,hL,hR] at H
    linarith
  change WeakRobinEigen K β lam u
  intro w
  obtain ⟨g,hg,ht⟩:=H1_smooth_dense_sequence K.region w
  have h1:=robin_bilinear_tendsto K β (fun _=>u) _ u w tendsto_const_nhds ht
  have hC:Continuous (fun w:H1 K.region=>⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ):=continuous_const.inner (H1Mass K.region).continuous
  have h2:=((hC.continuousAt.tendsto.comp ht)).const_mul lam
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n=>(H (g n) (hg n)).symm))
#print axioms cap_interval_mass_pair
#print axioms cap_interval_smooth_bilinear
#print axioms cap_classical_mode_weak
end RobinFull
