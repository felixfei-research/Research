import ChasmanRadialFluxProfile

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def plateRadialFluxVec {d:ℕ}(h:ℝ→ℝ)(j:Fin d)(x:Fin d→ℝ):ℝ:=
  plateRadialFluxCoefficient d h (actualRadius x)*x j

lemma actual_radius_contDiffAt_positive {d:ℕ}{x:Fin d→ℝ}(hx:0<actualRadius x):
    ContDiffAt ℝ 1 (actualRadius : (Fin d→ℝ)→ℝ) x:=by
  have hC:ContDiff ℝ 1 (fun y:Fin d→ℝ=>∑j,(y j)^2):=by fun_prop
  have H:0<∑j,(x j)^2:=by rw [←actual_radius_sq];positivity
  exact hC.contDiffAt.sqrt H.ne'

lemma plate_radial_fluxVec_contDiff {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h)
    {a:ℝ}(ha:0<a)(hBelow:∀t,t≤a→h t=0)(j:Fin d):
    ContDiff ℝ 1 (plateRadialFluxVec h j):=by
  have hC:=plate_radial_flux_contDiff hd hc ha hBelow
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:0<actualRadius x
  · exact (hC.contDiffAt.comp x (actual_radius_contDiffAt_positive hx)).mul ((contDiff_apply ℝ ℝ j).contDiffAt)
  · have he:(plateRadialFluxVec h j: (Fin d→ℝ)→ℝ)=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [actual_radius_continuous.continuousAt.eventually (gt_mem_nhds (show actualRadius x<a by linarith))] with y hy
      unfold plateRadialFluxVec
      rw [plate_radial_flux_below ha hBelow hy.le,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma plate_radial_fluxVec_support {d:ℕ}{h:ℝ→ℝ}(hc:Continuous h)
    {b:ℝ}(hb:b<1)(hAbove:∀t,b≤t→h t=0)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0)(j:Fin d):
    tsupport (plateRadialFluxVec h j)⊆{x|actualRadius x≤b}:=by
  apply closure_minimal
  · intro x hx
    by_contra hn
    have hh:b≤actualRadius x:=(lt_of_not_ge hn).le
    exact hx (by unfold plateRadialFluxVec;rw [plate_radial_flux_above hc hb hAbove hMean hh,zero_mul])
  · exact isClosed_le actual_radius_continuous continuous_const

lemma plate_radial_fluxVec_compact {d:ℕ}{h:ℝ→ℝ}(hc:Continuous h)
    {b:ℝ}(hb:b<1)(hAbove:∀t,b≤t→h t=0)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0)(j:Fin d):
    HasCompactSupport (plateRadialFluxVec h j) ∧ tsupport (plateRadialFluxVec h j)⊆actualOriginBall d:=by
  have HH:=plate_radial_fluxVec_support hc hb hAbove hMean j
  have hK:IsCompact {x:Fin d→ℝ|actualRadius x≤b}:=by
    have hB:Bornology.IsBounded {x:Fin d→ℝ|actualRadius x≤b}:=Metric.isBounded_closedBall.subset
      (fun x hx=>by rw [mem_closedBall,dist_zero_right];exact (actual_radius_dominates_norm x).trans hx)
    have H:=hB.isCompact_closure
    rw [(isClosed_le actual_radius_continuous continuous_const).closure_eq] at H
    exact H
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK (subset_closure.trans HH),?_⟩
  rw [actual_originBall_eq_radiusBall]
  exact fun _ hx=>(HH hx).trans_lt hb

lemma plate_partial_coordinate_chain {d:ℕ}{f:(Fin d→ℝ)→ℝ}(hf:ContDiff ℝ 1 f)
    (x:Fin d→ℝ)(j:Fin d){A:ℝ}
    (H:HasDerivAt (fun t=>f (actualRadialCoordinate x j t)) A 0):
    platePartial f j x=A:=by
  have hline:HasDerivAt (actualRadialCoordinate x j) (fun i=>actualDelta i j) 0:=
    hasDerivAt_pi.2 (fun i=>actual_coordinate_deriv x i j)
  have hfd:HasFDerivAt f (fderiv ℝ f x) (actualRadialCoordinate x j 0):=by
    rw [actual_radial_coordinate_zero]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  have hh:=hfd.comp_hasDerivAt 0 hline
  exact hh.unique H

theorem plate_radial_fluxVec_divergence {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h)
    {a:ℝ}(ha:0<a)(hBelow:∀t,t≤a→h t=0)
    (x:Fin d→ℝ)(hx:0<actualRadius x):
    (∑j,platePartial (plateRadialFluxVec h j) j x)=h (actualRadius x):=by
  let A:=plateRadialFluxCoefficient d h
  let r:=actualRadius x
  have hR:0<r:=hx
  have HP(j:Fin d):platePartial (plateRadialFluxVec h j) j x=
      (((h r-(d:ℝ)*A r)/r)*actualUnit x j)*x j+A r:=by
    apply plate_partial_coordinate_chain (plate_radial_fluxVec_contDiff hd hc ha hBelow j) x j
    have H:HasDerivAt A ((h r-(d:ℝ)*A r)/r) (actualRadius (actualRadialCoordinate x j 0)):=by
      rw [actual_radial_coordinate_zero];exact plate_radial_flux_deriv hd hc hx
    have H':=(H.comp 0 (actual_radius_coordinate_deriv x j hx)).mul (actual_coordinate_deriv x j j)
    convert H' using 1
    simp [actual_radial_coordinate_zero,actualDelta,r]
  rw [Finset.sum_congr rfl (fun j _=>HP j),Finset.sum_add_distrib]
  have HS:(∑j:Fin d,(((h r-(d:ℝ)*A r)/r)*actualUnit x j)*x j)=h r-(d:ℝ)*A r:=by
    have hU:=actual_unit_radius_norm x hx
    have H(j:Fin d):(((h r-(d:ℝ)*A r)/r)*actualUnit x j)*x j=
        (h r-(d:ℝ)*A r)*(actualUnit x j)^2:=by
      unfold actualUnit r
      field_simp [hx.ne'] <;> ring
    simp_rw [H,←Finset.mul_sum]
    rw [hU,mul_one]
  rw [HS]
  simp
  ring

theorem plate_radial_fluxVec_mass {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h)
    {a:ℝ}(ha:0<a)(hBelow:∀t,t≤a→h t=0)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0):
    (∑j,∫x in actualOriginBall d,(plateRadialFluxVec h j x)^2)≤
      (∫x in actualOriginBall d,(h (actualRadius x))^2)/(2*((d:ℝ)+2)):=by
  let A:=plateRadialFluxCoefficient d h
  let μ:=volume.restrict (actualOriginBall d)
  have hI(j:Fin d):Integrable (fun x=>(plateRadialFluxVec h j x)^2) μ:=by
    rw [show μ=volume.restrict (actualRadiusBall d 1) from congrArg (volume.restrict) (actual_originBall_eq_radiusBall d)]
    exact (plate_memLp_continuous_radiusBall (plate_radial_fluxVec_contDiff hd hc ha hBelow j).continuous).integrable_sq
  have HE:(fun x:Fin d→ℝ=>∑j,(plateRadialFluxVec h j x)^2)=
    (fun x=>(actualRadius x*A (actualRadius x))^2):=by
    funext x
    unfold plateRadialFluxVec
    rw [mul_pow,actual_radius_sq]
    simp_rw [mul_pow,←Finset.mul_sum]
    ring
  rw [←integral_finset_sum _ (fun j _=>hI j),HE]
  have hA:Continuous A:=(plate_radial_flux_contDiff hd hc ha hBelow).continuous
  change (∫x in actualOriginBall d,(actualRadius x*A (actualRadius x))^2)≤_
  rw [actual_radial_ball_integral hd (fun r=> (r*A r)^2) ((continuous_id.mul hA).pow 2).measurable,
    actual_radial_ball_integral hd (fun r=>h r^2) (hc.pow 2).measurable]
  have hE:=plate_radial_flux_mass_bound hd hc ha hBelow hMean
  unfold actualRadialDensity plateRadialWeight at *
  have E1:(fun r:ℝ=>(d:ℝ)*actualBallVolume d*r^(d-1)*(r*A r)^2)=
    (fun r=>((d:ℝ)*actualBallVolume d)*(r^(d-1)*(r*A r)^2)):=by funext r;ring
  have E2:(fun r:ℝ=>(d:ℝ)*actualBallVolume d*r^(d-1)*(h r)^2)=
    (fun r=>((d:ℝ)*actualBallVolume d)*(r^(d-1)*(h r)^2)):=by funext r;ring
  rw [E1,E2,integral_const_mul,integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hE (mul_nonneg (by positivity) (actual_ball_volume_positive d).le)

#print axioms plate_radial_fluxVec_compact
#print axioms plate_radial_fluxVec_divergence
#print axioms plate_radial_fluxVec_mass
end
end ChasmanFreePlate
