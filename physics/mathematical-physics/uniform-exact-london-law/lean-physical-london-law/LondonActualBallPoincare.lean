import LondonActualLocalPoincare
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The physical local Poincaré estimate on a ball, proved by actual
chord integrals and the affine-volume Jacobian. No local compactness
or spectral theorem assumed. -/
theorem actual_london_ball_poincare (hDim:Module.finrank ℝ E=3)(g:E→ℝ)(hg:ContDiff ℝ 1 g)
    {R:ℝ}(hR:0<R):
    let c:ℝ:=(∫x in closedBall (0:E) R,g x ∂μ)/(μ.real (closedBall (0:E) R))
    (∫x in closedBall (0:E) R,(g x-c)^2 ∂μ)≤
      16*R^2*(∫x in closedBall (0:E) R,‖londonAtomicGradient g x‖^2 ∂μ):=by
  let B:=closedBall (0:E) R
  let ν:=μ.restrict B
  haveI : IsFiniteMeasure ν:=⟨by unfold ν B;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  let π:=ν.prod ν
  let J:=Icc (0:ℝ) 1
  let τ:=volume.restrict J
  let m:=μ.real B
  let G:=fun x:E=>‖londonAtomicGradient g x‖^2
  let D:=fun p:E×E=>(g p.2-g p.1)^2
  let F:=fun p:E×E=>fun t:ℝ=>G ((1-t)•p.1+t•p.2)
  have hGc:Continuous G:=(london_atomic_gradient_actual g hg).1.norm.pow 2
  have hG0:∀x:E,0≤G x:=fun _=>sq_nonneg _
  have hgc:=hg.continuous
  have hDc:Continuous D:=by unfold D;fun_prop
  have hFc:Continuous (Function.uncurry F):=by unfold F Function.uncurry;fun_prop
  have hBc:IsCompact B:=isCompact_closedBall _ _
  have hJc:IsCompact J:=isCompact_Icc
  have hBp:IsCompact (B×ˢB):=hBc.prod hBc
  have hGB:Integrable G ν:=hGc.continuousOn.integrableOn_compact hBc
  have hDB:Integrable D π:=by
    unfold π ν;rw [Measure.prod_restrict]
    exact hDc.continuousOn.integrableOn_compact hBp
  have hFB:Integrable (Function.uncurry F) (π.prod τ):=by
    unfold π ν τ
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact hFc.continuousOn.integrableOn_compact (hBp.prod hJc)
  have hBmeas:MeasurableSet B:=measurableSet_closedBall
  have hJmeas:MeasurableSet J:=measurableSet_Icc
  have hπae:∀ᵐp:E×E ∂π,p∈B×ˢB:=by
    unfold π ν
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hBmeas.prod hBmeas)
  have hm:0<m:=by
    have h1:0<μ (ball (0:E) R):=isOpen_ball.measure_pos μ ⟨0,mem_ball_self hR⟩
    have h2:0<μ B:=h1.trans_le (measure_mono ball_subset_closedBall)
    exact ENNReal.toReal_pos h2.ne' measure_closedBall_lt_top.ne
  have hmν:ν.real univ=m:=by unfold ν m Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hτ:τ.real univ=1:=by unfold τ J Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc];norm_num
  have hπD:(∫p:E×E,D p ∂π)≤4*R^2*(∫p:E×E,∫t:ℝ,F p t ∂τ ∂π):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hDB (hFB.integral_prod_left.const_mul _)
    filter_upwards [hπae] with p hp
    exact london_ball_chord_bound g hg hR.le p.1 p.2 hp.1 hp.2
  have hFin(t:ℝ):Integrable (fun p:E×E=>F p t) π:=by
    unfold π ν;rw [Measure.prod_restrict]
    have H:Continuous (fun p:E×E=>F p t):=by unfold F;fun_prop
    exact H.continuousOn.integrableOn_compact hBp
  have hFi(t:ℝ)(x:E):Integrable (fun y:E=>F (x,y) t) ν:=by
    have H:Continuous (fun y:E=>F (x,y) t):=by unfold F;fun_prop
    exact H.continuousOn.integrableOn_compact hBc
  have hFii(t:ℝ)(y:E):Integrable (fun x:E=>F (x,y) t) ν:=by
    have H:Continuous (fun x:E=>F (x,y) t):=by unfold F;fun_prop
    exact H.continuousOn.integrableOn_compact hBc
  have hBound(t:ℝ)(ht:t∈J):(∫p:E×E,F p t ∂π)≤8*m*(∫x:E,G x ∂ν):=by
    have h0:0≤t:=ht.1
    have h1:t≤1:=ht.2
    rw [integral_prod _ (hFin t)]
    have hConst: (∫_:E,8*(∫x:E,G x ∂ν) ∂ν)=8*m*(∫x:E,G x ∂ν):=by
      rw [integral_const,hmν,smul_eq_mul];ring
    rw [←hConst]
    by_cases ht2:t≤1/2
    · have hSwap:=integral_integral_swap (f:=fun x y:E=>F (x,y) t) (hFin t)
      rw [hSwap]
      apply integral_mono_ae (hFin t).integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=μ) hBmeas] with y hy
      exact london_ball_affine_integral μ hDim G hGc hG0 h0 ht2 y hy
    · apply integral_mono_ae (hFin t).integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=μ) hBmeas] with x hx
      have H:=london_ball_affine_integral μ hDim G hGc hG0 (show 0≤1-t by linarith) (show 1-t≤1/2 by linarith) x hx
      convert H using 1
      apply integral_congr_ae
      filter_upwards [] with y
      unfold F
      rw [show 1-(1-t)=t by ring,add_comm]
  have hTot:(∫p:E×E,∫t:ℝ,F p t ∂τ ∂π)≤8*m*(∫x:E,G x ∂ν):=by
    rw [integral_integral_swap hFB]
    have hC: (∫t:ℝ,(8*m*(∫x:E,G x ∂ν)) ∂τ)=8*m*(∫x:E,G x ∂ν):=by rw [integral_const,hτ,one_smul]
    rw [←hC]
    apply integral_mono_ae hFB.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) hJmeas] with t ht
    exact hBound t ht
  let c:ℝ:=(∫x:E,g x ∂ν)/m
  change (∫x:E,(g x-c)^2 ∂ν)≤16*R^2*(∫x:E,G x ∂ν)
  have hgi:Integrable g ν:=hg.continuous.continuousOn.integrableOn_compact hBc
  have hg2i:Integrable (fun x:E=>(g x)^2) ν:=(hg.continuous.pow 2).continuousOn.integrableOn_compact hBc
  have hCI:Integrable (fun x:E=>(g x-c)^2) ν:=((hg.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hBc
  have hgPair:(∫p:E×E,D p ∂π)=2*m*(∫x:E,(g x-c)^2 ∂ν):=by
    rw [integral_prod D hDB]
    have hInner(x:E):(∫y:E,D (x,y) ∂ν)=(∫y:E,g y^2 ∂ν)-2*g x*(∫y:E,g y ∂ν)+m*(g x)^2:=by
      unfold D
      simp_rw [show ∀y:E,(g y-g x)^2=g y^2-(2*g x)*g y+(g x)^2 by intro y;ring]
      change (∫y:E,((fun y:E=>g y^2)-(fun y:E=>(2*g x)*g y)) y+(g x)^2 ∂ν)=_
      rw [integral_add (hg2i.sub (hgi.const_mul (2*g x))) (integrable_const _)]
      simp only [Pi.sub_apply]
      rw [integral_sub hg2i (hgi.const_mul (2*g x)),integral_const_mul,integral_const,hmν,smul_eq_mul]
    simp_rw [hInner]
    have hRead:(∫x:E,(g x-c)^2 ∂ν)=(∫x:E,(g x)^2 ∂ν)-2*c*(∫x:E,g x ∂ν)+m*c^2:=by
      simp_rw [show ∀x:E,(g x-c)^2=(g x)^2-(2*c)*g x+c^2 by intro x;ring]
      change (∫x:E,((fun x:E=>g x^2)-(fun x:E=>(2*c)*g x)) x+c^2 ∂ν)=_
      rw [integral_add (hg2i.sub (hgi.const_mul (2*c))) (integrable_const _)]
      simp only [Pi.sub_apply]
      rw [integral_sub hg2i (hgi.const_mul (2*c)),integral_const_mul,integral_const,hmν,smul_eq_mul]
    rw [hRead]
    have HH:(fun x:E=>(∫y:E,g y^2 ∂ν)-2*g x*(∫y:E,g y ∂ν)+m*(g x)^2)=(fun x:E=>(∫y:E,g y^2 ∂ν)-(2*(∫y:E,g y ∂ν))*g x+m*(g x)^2):=by funext x;ring
    rw [HH]
    change (∫x:E,((fun _ : E => (∫y:E,g y^2 ∂ν))-(fun x:E=>(2*(∫y:E,g y ∂ν))*g x)) x+(m*(g x)^2) ∂ν)=_
    rw [integral_add ((integrable_const _).sub (hgi.const_mul _)) (hg2i.const_mul _)]
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) (hgi.const_mul _),integral_const_mul,integral_const_mul,integral_const,hmν,smul_eq_mul]
    unfold c
    field_simp [hm.ne']
    ring
  rw [hgPair] at hπD
  have H:=mul_le_mul_of_nonneg_left hTot (show 0≤4*R^2 by positivity)
  have HE:2*m*(∫x:E,(g x-c)^2 ∂ν)≤2*m*(16*R^2*(∫x:E,G x ∂ν)):=by
    calc
      _≤_:=hπD.trans H
      _=_:=by ring
  exact le_of_mul_le_mul_left HE (by positivity)

#print axioms actual_london_ball_poincare
end
end LondonLower
